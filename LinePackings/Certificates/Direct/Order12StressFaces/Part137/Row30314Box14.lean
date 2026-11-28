module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30314_14_start : Option (Grid 12) := box30314_14_startRows.map Grid.ofRows
private theorem box30314_14_start_eq : (some (angleStart row30314Pattern row30314Cuts (208959985835573, 209329421742506))) = box30314_14_start := by decide +kernel

private theorem box30314_14_gram0_run : box30314_14_start.bind (run row30314Orientation.signs 0 0x0) = box30314_14_start :=
  run_from_zero row30314Orientation.signs 0 box30314_14_start

private def box30314_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_start 0 0 8 9 (113890835932555) false).map Grid.toRows)
private def box30314_14_gram0_left : Option (Grid 12) := box30314_14_gram0_leftRows.map Grid.ofRows
private theorem box30314_14_gram0_left_eq : splitChild? row30314Orientation.signs box30314_14_start 0 0 8 9 (113890835932555) false = box30314_14_gram0_left := by decide +kernel

private def box30314_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_start 0 0 8 9 (113890835932555) true).map Grid.toRows)
private def box30314_14_gram0_right : Option (Grid 12) := box30314_14_gram0_rightRows.map Grid.ofRows
private theorem box30314_14_gram0_right_eq : splitChild? row30314Orientation.signs box30314_14_start 0 0 8 9 (113890835932555) true = box30314_14_gram0_right := by decide +kernel

private theorem box30314_14_gram1_run : box30314_14_gram0_left.bind (run row30314Orientation.signs 0 0x0) = box30314_14_gram0_left :=
  run_from_zero row30314Orientation.signs 0 box30314_14_gram0_left

private def box30314_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram0_left 0 0 9 10 (115860414218537) false).map Grid.toRows)
private def box30314_14_gram1_left : Option (Grid 12) := box30314_14_gram1_leftRows.map Grid.ofRows
private theorem box30314_14_gram1_left_eq : splitChild? row30314Orientation.signs box30314_14_gram0_left 0 0 9 10 (115860414218537) false = box30314_14_gram1_left := by decide +kernel

private def box30314_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram0_left 0 0 9 10 (115860414218537) true).map Grid.toRows)
private def box30314_14_gram1_right : Option (Grid 12) := box30314_14_gram1_rightRows.map Grid.ofRows
private theorem box30314_14_gram1_right_eq : splitChild? row30314Orientation.signs box30314_14_gram0_left 0 0 9 10 (115860414218537) true = box30314_14_gram1_right := by decide +kernel

private def box30314_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_14_gram2_run0 : Option (Grid 12) := box30314_14_gram2_run0Rows.map Grid.ofRows
private theorem box30314_14_gram2_run0_eq : (box30314_14_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_14_gram2_run0 := by decide +kernel

private theorem box30314_14_gram2_run : box30314_14_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_14_gram2_run0 :=
  box30314_14_gram2_run0_eq

private def box30314_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram2_run0 0 0 8 9 (71334599095632) false).map Grid.toRows)
private def box30314_14_gram2_left : Option (Grid 12) := box30314_14_gram2_leftRows.map Grid.ofRows
private theorem box30314_14_gram2_left_eq : splitChild? row30314Orientation.signs box30314_14_gram2_run0 0 0 8 9 (71334599095632) false = box30314_14_gram2_left := by decide +kernel

private def box30314_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram2_run0 0 0 8 9 (71334599095632) true).map Grid.toRows)
private def box30314_14_gram2_right : Option (Grid 12) := box30314_14_gram2_rightRows.map Grid.ofRows
private theorem box30314_14_gram2_right_eq : splitChild? row30314Orientation.signs box30314_14_gram2_run0 0 0 8 9 (71334599095632) true = box30314_14_gram2_right := by decide +kernel

private def box30314_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498))).map Grid.toRows)
private def box30314_14_gram3_run0 : Option (Grid 12) := box30314_14_gram3_run0Rows.map Grid.ofRows
private theorem box30314_14_gram3_run0_eq : (box30314_14_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498)) = box30314_14_gram3_run0 := by decide +kernel

private theorem box30314_14_gram3_run : box30314_14_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498) = box30314_14_gram3_run0 :=
  box30314_14_gram3_run0_eq

def box30314_14_gram3 : Tree 12 := .close 2 0xb984b498
private theorem box30314_14_gram3_checked : box30314_14_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_14_gram3_run (by decide +kernel)

private def box30314_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram2_right.bind (run row30314Orientation.signs 2 0xb4988194))).map Grid.toRows)
private def box30314_14_gram4_run0 : Option (Grid 12) := box30314_14_gram4_run0Rows.map Grid.ofRows
private theorem box30314_14_gram4_run0_eq : (box30314_14_gram2_right.bind (run row30314Orientation.signs 2 0xb4988194)) = box30314_14_gram4_run0 := by decide +kernel

private theorem box30314_14_gram4_run : box30314_14_gram2_right.bind (run row30314Orientation.signs 2 0xb4988194) = box30314_14_gram4_run0 :=
  box30314_14_gram4_run0_eq

private def box30314_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram4_run0 0 0 9 10 (74288966524605) false).map Grid.toRows)
private def box30314_14_gram4_left : Option (Grid 12) := box30314_14_gram4_leftRows.map Grid.ofRows
private theorem box30314_14_gram4_left_eq : splitChild? row30314Orientation.signs box30314_14_gram4_run0 0 0 9 10 (74288966524605) false = box30314_14_gram4_left := by decide +kernel

private def box30314_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram4_run0 0 0 9 10 (74288966524605) true).map Grid.toRows)
private def box30314_14_gram4_right : Option (Grid 12) := box30314_14_gram4_rightRows.map Grid.ofRows
private theorem box30314_14_gram4_right_eq : splitChild? row30314Orientation.signs box30314_14_gram4_run0 0 0 9 10 (74288966524605) true = box30314_14_gram4_right := by decide +kernel

private def box30314_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram4_left.bind (run row30314Orientation.signs 15 0x8176617287a186a972a521a5a1957195a975819475a921a991a5a29591a4))).map Grid.toRows)
private def box30314_14_gram5_run0 : Option (Grid 12) := box30314_14_gram5_run0Rows.map Grid.ofRows
private theorem box30314_14_gram5_run0_eq : (box30314_14_gram4_left.bind (run row30314Orientation.signs 15 0x8176617287a186a972a521a5a1957195a975819475a921a991a5a29591a4)) = box30314_14_gram5_run0 := by decide +kernel

private theorem box30314_14_gram5_run : box30314_14_gram4_left.bind (run row30314Orientation.signs 15 0x8176617287a186a972a521a5a1957195a975819475a921a991a5a29591a4) = box30314_14_gram5_run0 :=
  box30314_14_gram5_run0_eq

def box30314_14_gram5 : Tree 12 := .close 15 0x8176617287a186a972a521a5a1957195a975819475a921a991a5a29591a4
private theorem box30314_14_gram5_checked : box30314_14_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_14_gram5_run (by decide +kernel)

private def box30314_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram4_right.bind (run row30314Orientation.signs 6 0x64b882a642b986a964a9b296))).map Grid.toRows)
private def box30314_14_gram6_run0 : Option (Grid 12) := box30314_14_gram6_run0Rows.map Grid.ofRows
private theorem box30314_14_gram6_run0_eq : (box30314_14_gram4_right.bind (run row30314Orientation.signs 6 0x64b882a642b986a964a9b296)) = box30314_14_gram6_run0 := by decide +kernel

private theorem box30314_14_gram6_run : box30314_14_gram4_right.bind (run row30314Orientation.signs 6 0x64b882a642b986a964a9b296) = box30314_14_gram6_run0 :=
  box30314_14_gram6_run0_eq

private def box30314_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram6_run0 0 0 8 9 (92612717514093) false).map Grid.toRows)
private def box30314_14_gram6_left : Option (Grid 12) := box30314_14_gram6_leftRows.map Grid.ofRows
private theorem box30314_14_gram6_left_eq : splitChild? row30314Orientation.signs box30314_14_gram6_run0 0 0 8 9 (92612717514093) false = box30314_14_gram6_left := by decide +kernel

private def box30314_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram6_run0 0 0 8 9 (92612717514093) true).map Grid.toRows)
private def box30314_14_gram6_right : Option (Grid 12) := box30314_14_gram6_rightRows.map Grid.ofRows
private theorem box30314_14_gram6_right_eq : splitChild? row30314Orientation.signs box30314_14_gram6_run0 0 0 8 9 (92612717514093) true = box30314_14_gram6_right := by decide +kernel

private def box30314_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram6_left.bind (run row30314Orientation.signs 5 0x54b863a8b498a3982198))).map Grid.toRows)
private def box30314_14_gram7_run0 : Option (Grid 12) := box30314_14_gram7_run0Rows.map Grid.ofRows
private theorem box30314_14_gram7_run0_eq : (box30314_14_gram6_left.bind (run row30314Orientation.signs 5 0x54b863a8b498a3982198)) = box30314_14_gram7_run0 := by decide +kernel

private theorem box30314_14_gram7_run : box30314_14_gram6_left.bind (run row30314Orientation.signs 5 0x54b863a8b498a3982198) = box30314_14_gram7_run0 :=
  box30314_14_gram7_run0_eq

private def box30314_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram7_run0 0 0 9 10 (95074690371571) false).map Grid.toRows)
private def box30314_14_gram7_left : Option (Grid 12) := box30314_14_gram7_leftRows.map Grid.ofRows
private theorem box30314_14_gram7_left_eq : splitChild? row30314Orientation.signs box30314_14_gram7_run0 0 0 9 10 (95074690371571) false = box30314_14_gram7_left := by decide +kernel

private def box30314_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram7_run0 0 0 9 10 (95074690371571) true).map Grid.toRows)
private def box30314_14_gram7_right : Option (Grid 12) := box30314_14_gram7_rightRows.map Grid.ofRows
private theorem box30314_14_gram7_right_eq : splitChild? row30314Orientation.signs box30314_14_gram7_run0 0 0 9 10 (95074690371571) true = box30314_14_gram7_right := by decide +kernel

private def box30314_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram7_left.bind (run row30314Orientation.signs 32 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6b1946194219464725491425161203120321031a742a6b29672a57195218596a491a4829481942194425175a974a964a954a921a9a49882a642a691a5a29591a4))).map Grid.toRows)
private def box30314_14_gram8_run0 : Option (Grid 12) := box30314_14_gram8_run0Rows.map Grid.ofRows
private theorem box30314_14_gram8_run0_eq : (box30314_14_gram7_left.bind (run row30314Orientation.signs 32 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6b1946194219464725491425161203120321031a742a6b29672a57195218596a491a4829481942194425175a974a964a954a921a9a49882a642a691a5a29591a4)) = box30314_14_gram8_run0 := by decide +kernel

private def box30314_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram8_run0.bind (run row30314Orientation.signs 32 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6))).map Grid.toRows)
private def box30314_14_gram8_run32 : Option (Grid 12) := box30314_14_gram8_run32Rows.map Grid.ofRows
private theorem box30314_14_gram8_run32_eq : (box30314_14_gram8_run0.bind (run row30314Orientation.signs 32 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6)) = box30314_14_gram8_run32 := by decide +kernel

private theorem box30314_14_gram8_run : box30314_14_gram7_left.bind (run row30314Orientation.signs 64 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6b1946194219464725491425161203120321031a742a6b29672a57195218596a491a4829481942194425175a974a964a954a921a9a49882a642a691a5a29591a4) = box30314_14_gram8_run32 :=
  run_from_eq row30314Orientation.signs 32 32 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6b1946194219464725491425161203120321031a742a6b29672a57195218596a491a4829481942194425175a974a964a954a921a9a49882a642a691a5a29591a4 box30314_14_gram8_run0_eq (box30314_14_gram8_run32_eq)

def box30314_14_gram8 : Tree 12 := .close 64 0xb3213120321031b6b19421949184918261728152b13263b192817241b231312082b681b631b642a6b294829421946472637261726152b13242517241321042a6b1946194219464725491425161203120321031a742a6b29672a57195218596a491a4829481942194425175a974a964a954a921a9a49882a642a691a5a29591a4
private theorem box30314_14_gram8_checked : box30314_14_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_14_gram8_run (by decide +kernel)

private def box30314_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram7_right.bind (run row30314Orientation.signs 26 0x3120321082b6b29421944251219442512194425142a6b296729696a42194425143b964b893a753a742a686a975a964a954a9a398))).map Grid.toRows)
private def box30314_14_gram9_run0 : Option (Grid 12) := box30314_14_gram9_run0Rows.map Grid.ofRows
private theorem box30314_14_gram9_run0_eq : (box30314_14_gram7_right.bind (run row30314Orientation.signs 26 0x3120321082b6b29421944251219442512194425142a6b296729696a42194425143b964b893a753a742a686a975a964a954a9a398)) = box30314_14_gram9_run0 := by decide +kernel

private theorem box30314_14_gram9_run : box30314_14_gram7_right.bind (run row30314Orientation.signs 26 0x3120321082b6b29421944251219442512194425142a6b296729696a42194425143b964b893a753a742a686a975a964a954a9a398) = box30314_14_gram9_run0 :=
  box30314_14_gram9_run0_eq

private def box30314_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram9_run0 0 0 8 9 (81973658304862) false).map Grid.toRows)
private def box30314_14_gram9_left : Option (Grid 12) := box30314_14_gram9_leftRows.map Grid.ofRows
private theorem box30314_14_gram9_left_eq : splitChild? row30314Orientation.signs box30314_14_gram9_run0 0 0 8 9 (81973658304862) false = box30314_14_gram9_left := by decide +kernel

private def box30314_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram9_run0 0 0 8 9 (81973658304862) true).map Grid.toRows)
private def box30314_14_gram9_right : Option (Grid 12) := box30314_14_gram9_rightRows.map Grid.ofRows
private theorem box30314_14_gram9_right_eq : splitChild? row30314Orientation.signs box30314_14_gram9_run0 0 0 8 9 (81973658304862) true = box30314_14_gram9_right := by decide +kernel

private def box30314_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram9_left.bind (run row30314Orientation.signs 32 0x43212130312032104298329893a782b631b62176a395b294b18461b3b263726371636392538243828152615265324251312032104298219882b671957285b2948294b1949184318465b3639253828152425131203210b39863984398429893a782b631b5b2948294b1942194425187a954b8b498b398a398))).map Grid.toRows)
private def box30314_14_gram10_run0 : Option (Grid 12) := box30314_14_gram10_run0Rows.map Grid.ofRows
private theorem box30314_14_gram10_run0_eq : (box30314_14_gram9_left.bind (run row30314Orientation.signs 32 0x43212130312032104298329893a782b631b62176a395b294b18461b3b263726371636392538243828152615265324251312032104298219882b671957285b2948294b1949184318465b3639253828152425131203210b39863984398429893a782b631b5b2948294b1942194425187a954b8b498b398a398)) = box30314_14_gram10_run0 := by decide +kernel

private def box30314_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram10_run0.bind (run row30314Orientation.signs 28 0x43212130312032104298329893a782b631b62176a395b294b18461b3b2637263716363925382438281526152653242513120321042982198))).map Grid.toRows)
private def box30314_14_gram10_run32 : Option (Grid 12) := box30314_14_gram10_run32Rows.map Grid.ofRows
private theorem box30314_14_gram10_run32_eq : (box30314_14_gram10_run0.bind (run row30314Orientation.signs 28 0x43212130312032104298329893a782b631b62176a395b294b18461b3b2637263716363925382438281526152653242513120321042982198)) = box30314_14_gram10_run32 := by decide +kernel

private theorem box30314_14_gram10_run : box30314_14_gram9_left.bind (run row30314Orientation.signs 60 0x43212130312032104298329893a782b631b62176a395b294b18461b3b263726371636392538243828152615265324251312032104298219882b671957285b2948294b1949184318465b3639253828152425131203210b39863984398429893a782b631b5b2948294b1942194425187a954b8b498b398a398) = box30314_14_gram10_run32 :=
  run_from_eq row30314Orientation.signs 32 28 0x43212130312032104298329893a782b631b62176a395b294b18461b3b263726371636392538243828152615265324251312032104298219882b671957285b2948294b1949184318465b3639253828152425131203210b39863984398429893a782b631b5b2948294b1942194425187a954b8b498b398a398 box30314_14_gram10_run0_eq (box30314_14_gram10_run32_eq)

def box30314_14_gram10 : Tree 12 := .close 60 0x43212130312032104298329893a782b631b62176a395b294b18461b3b263726371636392538243828152615265324251312032104298219882b671957285b2948294b1949184318465b3639253828152425131203210b39863984398429893a782b631b5b2948294b1942194425187a954b8b498b398a398
private theorem box30314_14_gram10_checked : box30314_14_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box30314_14_gram10_run (by decide +kernel)

private def box30314_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram9_right.bind (run row30314Orientation.signs 32 0x916496b39182815261526532321064b863a8b3983198219893a782b6b2948294918465b3815242513120321086a954b863a8b498b398a398539842983195218582948194))).map Grid.toRows)
private def box30314_14_gram11_run0 : Option (Grid 12) := box30314_14_gram11_run0Rows.map Grid.ofRows
private theorem box30314_14_gram11_run0_eq : (box30314_14_gram9_right.bind (run row30314Orientation.signs 32 0x916496b39182815261526532321064b863a8b3983198219893a782b6b2948294918465b3815242513120321086a954b863a8b498b398a398539842983195218582948194)) = box30314_14_gram11_run0 := by decide +kernel

private def box30314_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram11_run0.bind (run row30314Orientation.signs 2 0x916496b3))).map Grid.toRows)
private def box30314_14_gram11_run32 : Option (Grid 12) := box30314_14_gram11_run32Rows.map Grid.ofRows
private theorem box30314_14_gram11_run32_eq : (box30314_14_gram11_run0.bind (run row30314Orientation.signs 2 0x916496b3)) = box30314_14_gram11_run32 := by decide +kernel

private theorem box30314_14_gram11_run : box30314_14_gram9_right.bind (run row30314Orientation.signs 34 0x916496b39182815261526532321064b863a8b3983198219893a782b6b2948294918465b3815242513120321086a954b863a8b498b398a398539842983195218582948194) = box30314_14_gram11_run32 :=
  run_from_eq row30314Orientation.signs 32 2 0x916496b39182815261526532321064b863a8b3983198219893a782b6b2948294918465b3815242513120321086a954b863a8b498b398a398539842983195218582948194 box30314_14_gram11_run0_eq (box30314_14_gram11_run32_eq)

def box30314_14_gram11 : Tree 12 := .close 34 0x916496b39182815261526532321064b863a8b3983198219893a782b6b2948294918465b3815242513120321086a954b863a8b498b398a398539842983195218582948194
private theorem box30314_14_gram11_checked : box30314_14_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30314_14_gram11_run (by decide +kernel)

def box30314_14_gram9 : Tree 12 := .split 26 0x3120321082b6b29421944251219442512194425142a6b296729696a42194425143b964b893a753a742a686a975a964a954a9a398 8 9 (81973658304862) box30314_14_gram10 box30314_14_gram11
private theorem box30314_14_gram9_checked : box30314_14_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30314_14_gram9_run box30314_14_gram9_left_eq box30314_14_gram9_right_eq box30314_14_gram10_checked box30314_14_gram11_checked

def box30314_14_gram7 : Tree 12 := .split 5 0x54b863a8b498a3982198 9 10 (95074690371571) box30314_14_gram8 box30314_14_gram9
private theorem box30314_14_gram7_checked : box30314_14_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_14_gram7_run box30314_14_gram7_left_eq box30314_14_gram7_right_eq box30314_14_gram8_checked box30314_14_gram9_checked

private def box30314_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram6_right.bind (run row30314Orientation.signs 15 0x21944251219442a6b296425196b864b882a686a954b8b498a39821988194))).map Grid.toRows)
private def box30314_14_gram12_run0 : Option (Grid 12) := box30314_14_gram12_run0Rows.map Grid.ofRows
private theorem box30314_14_gram12_run0_eq : (box30314_14_gram6_right.bind (run row30314Orientation.signs 15 0x21944251219442a6b296425196b864b882a686a954b8b498a39821988194)) = box30314_14_gram12_run0 := by decide +kernel

private theorem box30314_14_gram12_run : box30314_14_gram6_right.bind (run row30314Orientation.signs 15 0x21944251219442a6b296425196b864b882a686a954b8b498a39821988194) = box30314_14_gram12_run0 :=
  box30314_14_gram12_run0_eq

private def box30314_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram12_run0 0 0 9 10 (95074690371571) false).map Grid.toRows)
private def box30314_14_gram12_left : Option (Grid 12) := box30314_14_gram12_leftRows.map Grid.ofRows
private theorem box30314_14_gram12_left_eq : splitChild? row30314Orientation.signs box30314_14_gram12_run0 0 0 9 10 (95074690371571) false = box30314_14_gram12_left := by decide +kernel

private def box30314_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_14_gram12_run0 0 0 9 10 (95074690371571) true).map Grid.toRows)
private def box30314_14_gram12_right : Option (Grid 12) := box30314_14_gram12_rightRows.map Grid.ofRows
private theorem box30314_14_gram12_right_eq : splitChild? row30314Orientation.signs box30314_14_gram12_run0 0 0 9 10 (95074690371571) true = box30314_14_gram12_right := by decide +kernel

private def box30314_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram12_left.bind (run row30314Orientation.signs 18 0x918491828152825182b62185b29482948194425154a982a642a691a5a29591a421944251))).map Grid.toRows)
private def box30314_14_gram13_run0 : Option (Grid 12) := box30314_14_gram13_run0Rows.map Grid.ofRows
private theorem box30314_14_gram13_run0_eq : (box30314_14_gram12_left.bind (run row30314Orientation.signs 18 0x918491828152825182b62185b29482948194425154a982a642a691a5a29591a421944251)) = box30314_14_gram13_run0 := by decide +kernel

private theorem box30314_14_gram13_run : box30314_14_gram12_left.bind (run row30314Orientation.signs 18 0x918491828152825182b62185b29482948194425154a982a642a691a5a29591a421944251) = box30314_14_gram13_run0 :=
  box30314_14_gram13_run0_eq

def box30314_14_gram13 : Tree 12 := .close 18 0x918491828152825182b62185b29482948194425154a982a642a691a5a29591a421944251
private theorem box30314_14_gram13_checked : box30314_14_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30314_14_gram13_run (by decide +kernel)

private def box30314_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram12_right.bind (run row30314Orientation.signs 26 0x926496b364929642425196b864b863a8b39854b793a742a6218582942194b793425186a975a964a954a9b398a39893a7829696a4))).map Grid.toRows)
private def box30314_14_gram14_run0 : Option (Grid 12) := box30314_14_gram14_run0Rows.map Grid.ofRows
private theorem box30314_14_gram14_run0_eq : (box30314_14_gram12_right.bind (run row30314Orientation.signs 26 0x926496b364929642425196b864b863a8b39854b793a742a6218582942194b793425186a975a964a954a9b398a39893a7829696a4)) = box30314_14_gram14_run0 := by decide +kernel

private theorem box30314_14_gram14_run : box30314_14_gram12_right.bind (run row30314Orientation.signs 26 0x926496b364929642425196b864b863a8b39854b793a742a6218582942194b793425186a975a964a954a9b398a39893a7829696a4) = box30314_14_gram14_run0 :=
  box30314_14_gram14_run0_eq

def box30314_14_gram14 : Tree 12 := .close 26 0x926496b364929642425196b864b863a8b39854b793a742a6218582942194b793425186a975a964a954a9b398a39893a7829696a4
private theorem box30314_14_gram14_checked : box30314_14_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box30314_14_gram14_run (by decide +kernel)

def box30314_14_gram12 : Tree 12 := .split 15 0x21944251219442a6b296425196b864b882a686a954b8b498a39821988194 9 10 (95074690371571) box30314_14_gram13 box30314_14_gram14
private theorem box30314_14_gram12_checked : box30314_14_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30314_14_gram12_run box30314_14_gram12_left_eq box30314_14_gram12_right_eq box30314_14_gram13_checked box30314_14_gram14_checked

def box30314_14_gram6 : Tree 12 := .split 6 0x64b882a642b986a964a9b296 8 9 (92612717514093) box30314_14_gram7 box30314_14_gram12
private theorem box30314_14_gram6_checked : box30314_14_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_14_gram6_run box30314_14_gram6_left_eq box30314_14_gram6_right_eq box30314_14_gram7_checked box30314_14_gram12_checked

def box30314_14_gram4 : Tree 12 := .split 2 0xb4988194 9 10 (74288966524605) box30314_14_gram5 box30314_14_gram6
private theorem box30314_14_gram4_checked : box30314_14_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_14_gram4_run box30314_14_gram4_left_eq box30314_14_gram4_right_eq box30314_14_gram5_checked box30314_14_gram6_checked

def box30314_14_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (71334599095632) box30314_14_gram3 box30314_14_gram4
private theorem box30314_14_gram2_checked : box30314_14_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_14_gram2_run box30314_14_gram2_left_eq box30314_14_gram2_right_eq box30314_14_gram3_checked box30314_14_gram4_checked

private def box30314_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram1_right.bind (run row30314Orientation.signs 32 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba21ba42a6a496b296a2966194549292a5a195719596a4b1a491a4ba94b19475a9b4a954a942a6a496a296a19596a461a4a96442b964b886a9b4a964a9a39791a4))).map Grid.toRows)
private def box30314_14_gram15_run0 : Option (Grid 12) := box30314_14_gram15_run0Rows.map Grid.ofRows
private theorem box30314_14_gram15_run0_eq : (box30314_14_gram1_right.bind (run row30314Orientation.signs 32 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba21ba42a6a496b296a2966194549292a5a195719596a4b1a491a4ba94b19475a9b4a954a942a6a496a296a19596a461a4a96442b964b886a9b4a964a9a39791a4)) = box30314_14_gram15_run0 := by decide +kernel

private def box30314_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram15_run0.bind (run row30314Orientation.signs 32 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba))).map Grid.toRows)
private def box30314_14_gram15_run32 : Option (Grid 12) := box30314_14_gram15_run32Rows.map Grid.ofRows
private theorem box30314_14_gram15_run32_eq : (box30314_14_gram15_run0.bind (run row30314Orientation.signs 32 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba)) = box30314_14_gram15_run32 := by decide +kernel

private def box30314_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram15_run32.bind (run row30314Orientation.signs 28 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195))).map Grid.toRows)
private def box30314_14_gram15_run64 : Option (Grid 12) := box30314_14_gram15_run64Rows.map Grid.ofRows
private theorem box30314_14_gram15_run64_eq : (box30314_14_gram15_run32.bind (run row30314Orientation.signs 28 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195)) = box30314_14_gram15_run64 := by decide +kernel

private theorem box30314_14_gram15_run : box30314_14_gram1_right.bind (run row30314Orientation.signs 92 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba21ba42a6a496b296a2966194549292a5a195719596a4b1a491a4ba94b19475a9b4a954a942a6a496a296a19596a461a4a96442b964b886a9b4a964a9a39791a4) = box30314_14_gram15_run64 :=
  run_from_eq row30314Orientation.signs 32 60 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba21ba42a6a496b296a2966194549292a5a195719596a4b1a491a4ba94b19475a9b4a954a942a6a496a296a19596a461a4a96442b964b886a9b4a964a9a39791a4 box30314_14_gram15_run0_eq (run_from_eq row30314Orientation.signs 32 28 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba box30314_14_gram15_run32_eq (box30314_14_gram15_run64_eq))

def box30314_14_gram15 : Tree 12 := .close 92 0x6152653253b165a1321063a853a731a721a671b5a195b1a46194b1637163639291626152a3b165a1a2413120321031ba63a893a792a5a195b1a4ba9461942194659291626152a3b165a142513120b796a496a29692a5a19596a4b1a491a471a4ba9421945492615265a142513210219465925492425131ba21ba42a6a496b296a2966194549292a5a195719596a4b1a491a4ba94b19475a9b4a954a942a6a496a296a19596a461a4a96442b964b886a9b4a964a9a39791a4
private theorem box30314_14_gram15_checked : box30314_14_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box30314_14_gram15_run (by decide +kernel)

def box30314_14_gram1 : Tree 12 := .split 0 0x0 9 10 (115860414218537) box30314_14_gram2 box30314_14_gram15
private theorem box30314_14_gram1_checked : box30314_14_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_14_gram1_run box30314_14_gram1_left_eq box30314_14_gram1_right_eq box30314_14_gram2_checked box30314_14_gram15_checked

private def box30314_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram0_right.bind (run row30314Orientation.signs 32 0x9184918281529832825121858294819421944251321054b842b854b7b2969185b79385938293215342b996b831a8b49893858194985353a786a97598a398539882959185))).map Grid.toRows)
private def box30314_14_gram16_run0 : Option (Grid 12) := box30314_14_gram16_run0Rows.map Grid.ofRows
private theorem box30314_14_gram16_run0_eq : (box30314_14_gram0_right.bind (run row30314Orientation.signs 32 0x9184918281529832825121858294819421944251321054b842b854b7b2969185b79385938293215342b996b831a8b49893858194985353a786a97598a398539882959185)) = box30314_14_gram16_run0 := by decide +kernel

private def box30314_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_14_gram16_run0.bind (run row30314Orientation.signs 2 0x91849182))).map Grid.toRows)
private def box30314_14_gram16_run32 : Option (Grid 12) := box30314_14_gram16_run32Rows.map Grid.ofRows
private theorem box30314_14_gram16_run32_eq : (box30314_14_gram16_run0.bind (run row30314Orientation.signs 2 0x91849182)) = box30314_14_gram16_run32 := by decide +kernel

private theorem box30314_14_gram16_run : box30314_14_gram0_right.bind (run row30314Orientation.signs 34 0x9184918281529832825121858294819421944251321054b842b854b7b2969185b79385938293215342b996b831a8b49893858194985353a786a97598a398539882959185) = box30314_14_gram16_run32 :=
  run_from_eq row30314Orientation.signs 32 2 0x9184918281529832825121858294819421944251321054b842b854b7b2969185b79385938293215342b996b831a8b49893858194985353a786a97598a398539882959185 box30314_14_gram16_run0_eq (box30314_14_gram16_run32_eq)

def box30314_14_gram16 : Tree 12 := .close 34 0x9184918281529832825121858294819421944251321054b842b854b7b2969185b79385938293215342b996b831a8b49893858194985353a786a97598a398539882959185
private theorem box30314_14_gram16_checked : box30314_14_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box30314_14_gram16_run (by decide +kernel)

def box30314_14_gram0 : Tree 12 := .split 0 0x0 8 9 (113890835932555) box30314_14_gram1 box30314_14_gram16
private theorem box30314_14_gram0_checked : box30314_14_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_14_start = true :=
  Tree.checkToFrom_split_eq box30314_14_gram0_run box30314_14_gram0_left_eq box30314_14_gram0_right_eq box30314_14_gram1_checked box30314_14_gram16_checked

def box30314_14 : CoherenceTree 12 := .box box30314_14_gram0

theorem box30314_14_checked : box30314_14.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30314_14_gram0)
    box30314_14_start_eq box30314_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
