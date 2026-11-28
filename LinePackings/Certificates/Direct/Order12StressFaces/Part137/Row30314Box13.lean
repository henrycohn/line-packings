module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30314_13_start : Option (Grid 12) := box30314_13_startRows.map Grid.ofRows
private theorem box30314_13_start_eq : (some (angleStart row30314Pattern row30314Cuts (208590549928640, 208959985835573))) = box30314_13_start := by decide +kernel

private def box30314_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_start.bind (run row30314Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box30314_13_gram0_run0 : Option (Grid 12) := box30314_13_gram0_run0Rows.map Grid.ofRows
private theorem box30314_13_gram0_run0_eq : (box30314_13_start.bind (run row30314Orientation.signs 1 0x54a1)) = box30314_13_gram0_run0 := by decide +kernel

private theorem box30314_13_gram0_run : box30314_13_start.bind (run row30314Orientation.signs 1 0x54a1) = box30314_13_gram0_run0 :=
  box30314_13_gram0_run0_eq

private def box30314_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram0_run0 0 0 8 9 (113807947509048) false).map Grid.toRows)
private def box30314_13_gram0_left : Option (Grid 12) := box30314_13_gram0_leftRows.map Grid.ofRows
private theorem box30314_13_gram0_left_eq : splitChild? row30314Orientation.signs box30314_13_gram0_run0 0 0 8 9 (113807947509048) false = box30314_13_gram0_left := by decide +kernel

private def box30314_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram0_run0 0 0 8 9 (113807947509048) true).map Grid.toRows)
private def box30314_13_gram0_right : Option (Grid 12) := box30314_13_gram0_rightRows.map Grid.ofRows
private theorem box30314_13_gram0_right_eq : splitChild? row30314Orientation.signs box30314_13_gram0_run0 0 0 8 9 (113807947509048) true = box30314_13_gram0_right := by decide +kernel

private def box30314_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_13_gram1_run0 : Option (Grid 12) := box30314_13_gram1_run0Rows.map Grid.ofRows
private theorem box30314_13_gram1_run0_eq : (box30314_13_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_13_gram1_run0 := by decide +kernel

private theorem box30314_13_gram1_run : box30314_13_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_13_gram1_run0 :=
  box30314_13_gram1_run0_eq

private def box30314_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram1_run0 0 0 9 10 (115808682528918) false).map Grid.toRows)
private def box30314_13_gram1_left : Option (Grid 12) := box30314_13_gram1_leftRows.map Grid.ofRows
private theorem box30314_13_gram1_left_eq : splitChild? row30314Orientation.signs box30314_13_gram1_run0 0 0 9 10 (115808682528918) false = box30314_13_gram1_left := by decide +kernel

private def box30314_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram1_run0 0 0 9 10 (115808682528918) true).map Grid.toRows)
private def box30314_13_gram1_right : Option (Grid 12) := box30314_13_gram1_rightRows.map Grid.ofRows
private theorem box30314_13_gram1_right_eq : splitChild? row30314Orientation.signs box30314_13_gram1_run0 0 0 9 10 (115808682528918) true = box30314_13_gram1_right := by decide +kernel

private def box30314_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_13_gram2_run0 : Option (Grid 12) := box30314_13_gram2_run0Rows.map Grid.ofRows
private theorem box30314_13_gram2_run0_eq : (box30314_13_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_13_gram2_run0 := by decide +kernel

private theorem box30314_13_gram2_run : box30314_13_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_13_gram2_run0 :=
  box30314_13_gram2_run0_eq

private def box30314_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram2_run0 0 0 8 9 (70745119805688) false).map Grid.toRows)
private def box30314_13_gram2_left : Option (Grid 12) := box30314_13_gram2_leftRows.map Grid.ofRows
private theorem box30314_13_gram2_left_eq : splitChild? row30314Orientation.signs box30314_13_gram2_run0 0 0 8 9 (70745119805688) false = box30314_13_gram2_left := by decide +kernel

private def box30314_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram2_run0 0 0 8 9 (70745119805688) true).map Grid.toRows)
private def box30314_13_gram2_right : Option (Grid 12) := box30314_13_gram2_rightRows.map Grid.ofRows
private theorem box30314_13_gram2_right_eq : splitChild? row30314Orientation.signs box30314_13_gram2_run0 0 0 8 9 (70745119805688) true = box30314_13_gram2_right := by decide +kernel

private def box30314_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498))).map Grid.toRows)
private def box30314_13_gram3_run0 : Option (Grid 12) := box30314_13_gram3_run0Rows.map Grid.ofRows
private theorem box30314_13_gram3_run0_eq : (box30314_13_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498)) = box30314_13_gram3_run0 := by decide +kernel

private theorem box30314_13_gram3_run : box30314_13_gram2_left.bind (run row30314Orientation.signs 2 0xb984b498) = box30314_13_gram3_run0 :=
  box30314_13_gram3_run0_eq

def box30314_13_gram3 : Tree 12 := .close 2 0xb984b498
private theorem box30314_13_gram3_checked : box30314_13_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_13_gram3_run (by decide +kernel)

private def box30314_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram2_right.bind (run row30314Orientation.signs 2 0x86a98295))).map Grid.toRows)
private def box30314_13_gram4_run0 : Option (Grid 12) := box30314_13_gram4_run0Rows.map Grid.ofRows
private theorem box30314_13_gram4_run0_eq : (box30314_13_gram2_right.bind (run row30314Orientation.signs 2 0x86a98295)) = box30314_13_gram4_run0 := by decide +kernel

private theorem box30314_13_gram4_run : box30314_13_gram2_right.bind (run row30314Orientation.signs 2 0x86a98295) = box30314_13_gram4_run0 :=
  box30314_13_gram4_run0_eq

private def box30314_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram4_run0 0 0 9 10 (73746222335493) false).map Grid.toRows)
private def box30314_13_gram4_left : Option (Grid 12) := box30314_13_gram4_leftRows.map Grid.ofRows
private theorem box30314_13_gram4_left_eq : splitChild? row30314Orientation.signs box30314_13_gram4_run0 0 0 9 10 (73746222335493) false = box30314_13_gram4_left := by decide +kernel

private def box30314_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram4_run0 0 0 9 10 (73746222335493) true).map Grid.toRows)
private def box30314_13_gram4_right : Option (Grid 12) := box30314_13_gram4_rightRows.map Grid.ofRows
private theorem box30314_13_gram4_right_eq : splitChild? row30314Orientation.signs box30314_13_gram4_run0 0 0 9 10 (73746222335493) true = box30314_13_gram4_right := by decide +kernel

private def box30314_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram4_left.bind (run row30314Orientation.signs 17 0x876287a1825186a981a972a521a5a1957195a975819475a921a982a691a5a29591a4))).map Grid.toRows)
private def box30314_13_gram5_run0 : Option (Grid 12) := box30314_13_gram5_run0Rows.map Grid.ofRows
private theorem box30314_13_gram5_run0_eq : (box30314_13_gram4_left.bind (run row30314Orientation.signs 17 0x876287a1825186a981a972a521a5a1957195a975819475a921a982a691a5a29591a4)) = box30314_13_gram5_run0 := by decide +kernel

private theorem box30314_13_gram5_run : box30314_13_gram4_left.bind (run row30314Orientation.signs 17 0x876287a1825186a981a972a521a5a1957195a975819475a921a982a691a5a29591a4) = box30314_13_gram5_run0 :=
  box30314_13_gram5_run0_eq

def box30314_13_gram5 : Tree 12 := .close 17 0x876287a1825186a981a972a521a5a1957195a975819475a921a982a691a5a29591a4
private theorem box30314_13_gram5_checked : box30314_13_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_13_gram5_run (by decide +kernel)

private def box30314_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram4_right.bind (run row30314Orientation.signs 8 0x64b882a642b986a975a964a921a9b296))).map Grid.toRows)
private def box30314_13_gram6_run0 : Option (Grid 12) := box30314_13_gram6_run0Rows.map Grid.ofRows
private theorem box30314_13_gram6_run0_eq : (box30314_13_gram4_right.bind (run row30314Orientation.signs 8 0x64b882a642b986a975a964a921a9b296)) = box30314_13_gram6_run0 := by decide +kernel

private theorem box30314_13_gram6_run : box30314_13_gram4_right.bind (run row30314Orientation.signs 8 0x64b882a642b986a975a964a921a9b296) = box30314_13_gram6_run0 :=
  box30314_13_gram6_run0_eq

private def box30314_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram6_run0 0 0 8 9 (92276533657368) false).map Grid.toRows)
private def box30314_13_gram6_left : Option (Grid 12) := box30314_13_gram6_leftRows.map Grid.ofRows
private theorem box30314_13_gram6_left_eq : splitChild? row30314Orientation.signs box30314_13_gram6_run0 0 0 8 9 (92276533657368) false = box30314_13_gram6_left := by decide +kernel

private def box30314_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram6_run0 0 0 8 9 (92276533657368) true).map Grid.toRows)
private def box30314_13_gram6_right : Option (Grid 12) := box30314_13_gram6_rightRows.map Grid.ofRows
private theorem box30314_13_gram6_right_eq : splitChild? row30314Orientation.signs box30314_13_gram6_run0 0 0 8 9 (92276533657368) true = box30314_13_gram6_right := by decide +kernel

private def box30314_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram6_left.bind (run row30314Orientation.signs 4 0x54b863a8b498a398))).map Grid.toRows)
private def box30314_13_gram7_run0 : Option (Grid 12) := box30314_13_gram7_run0Rows.map Grid.ofRows
private theorem box30314_13_gram7_run0_eq : (box30314_13_gram6_left.bind (run row30314Orientation.signs 4 0x54b863a8b498a398)) = box30314_13_gram7_run0 := by decide +kernel

private theorem box30314_13_gram7_run : box30314_13_gram6_left.bind (run row30314Orientation.signs 4 0x54b863a8b498a398) = box30314_13_gram7_run0 :=
  box30314_13_gram7_run0_eq

private def box30314_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram7_run0 0 0 9 10 (94777452432205) false).map Grid.toRows)
private def box30314_13_gram7_left : Option (Grid 12) := box30314_13_gram7_leftRows.map Grid.ofRows
private theorem box30314_13_gram7_left_eq : splitChild? row30314Orientation.signs box30314_13_gram7_run0 0 0 9 10 (94777452432205) false = box30314_13_gram7_left := by decide +kernel

private def box30314_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram7_run0 0 0 9 10 (94777452432205) true).map Grid.toRows)
private def box30314_13_gram7_right : Option (Grid 12) := box30314_13_gram7_rightRows.map Grid.ofRows
private theorem box30314_13_gram7_right_eq : splitChild? row30314Orientation.signs box30314_13_gram7_run0 0 0 9 10 (94777452432205) true = box30314_13_gram7_right := by decide +kernel

private def box30314_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram7_left.bind (run row30314Orientation.signs 32 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152825142513120321081a954b831a742a6b29672a57195218596a491a48294819421946472425185a975a974a954a972a921a9a49882a642a672a591a5a29591a4))).map Grid.toRows)
private def box30314_13_gram8_run0 : Option (Grid 12) := box30314_13_gram8_run0Rows.map Grid.ofRows
private theorem box30314_13_gram8_run0_eq : (box30314_13_gram7_left.bind (run row30314Orientation.signs 32 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152825142513120321081a954b831a742a6b29672a57195218596a491a48294819421946472425185a975a974a954a972a921a9a49882a642a672a591a5a29591a4)) = box30314_13_gram8_run0 := by decide +kernel

private def box30314_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram8_run0.bind (run row30314Orientation.signs 27 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152))).map Grid.toRows)
private def box30314_13_gram8_run32 : Option (Grid 12) := box30314_13_gram8_run32Rows.map Grid.ofRows
private theorem box30314_13_gram8_run32_eq : (box30314_13_gram8_run0.bind (run row30314Orientation.signs 27 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152)) = box30314_13_gram8_run32 := by decide +kernel

private theorem box30314_13_gram8_run : box30314_13_gram7_left.bind (run row30314Orientation.signs 59 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152825142513120321081a954b831a742a6b29672a57195218596a491a48294819421946472425185a975a974a954a972a921a9a49882a642a672a591a5a29591a4) = box30314_13_gram8_run32 :=
  run_from_eq row30314Orientation.signs 32 27 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152825142513120321081a954b831a742a6b29672a57195218596a491a48294819421946472425185a975a974a954a972a921a9a49882a642a672a591a5a29591a4 box30314_13_gram8_run0_eq (box30314_13_gram8_run32_eq)

def box30314_13_gram8 : Tree 12 := .close 59 0x4321213031203210219882b631b642a6a295b294b194918443829182647263726172815292817241321082b642a6b294617464726152825142513120321081a954b831a742a6b29672a57195218596a491a48294819421946472425185a975a974a954a972a921a9a49882a642a672a591a5a29591a4
private theorem box30314_13_gram8_checked : box30314_13_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_13_gram8_run (by decide +kernel)

private def box30314_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram7_right.bind (run row30314Orientation.signs 23 0x82b6b29482944251312032102194425142a6b29696a42194425143b964b893a753a742a686a975a964a954a9a398))).map Grid.toRows)
private def box30314_13_gram9_run0 : Option (Grid 12) := box30314_13_gram9_run0Rows.map Grid.ofRows
private theorem box30314_13_gram9_run0_eq : (box30314_13_gram7_right.bind (run row30314Orientation.signs 23 0x82b6b29482944251312032102194425142a6b29696a42194425143b964b893a753a742a686a975a964a954a9a398)) = box30314_13_gram9_run0 := by decide +kernel

private theorem box30314_13_gram9_run : box30314_13_gram7_right.bind (run row30314Orientation.signs 23 0x82b6b29482944251312032102194425142a6b29696a42194425143b964b893a753a742a686a975a964a954a9a398) = box30314_13_gram9_run0 :=
  box30314_13_gram9_run0_eq

private def box30314_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram9_run0 0 0 8 9 (81510826731528) false).map Grid.toRows)
private def box30314_13_gram9_left : Option (Grid 12) := box30314_13_gram9_leftRows.map Grid.ofRows
private theorem box30314_13_gram9_left_eq : splitChild? row30314Orientation.signs box30314_13_gram9_run0 0 0 8 9 (81510826731528) false = box30314_13_gram9_left := by decide +kernel

private def box30314_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram9_run0 0 0 8 9 (81510826731528) true).map Grid.toRows)
private def box30314_13_gram9_right : Option (Grid 12) := box30314_13_gram9_rightRows.map Grid.ofRows
private theorem box30314_13_gram9_right_eq : splitChild? row30314Orientation.signs box30314_13_gram9_run0 0 0 8 9 (81510826731528) true = box30314_13_gram9_right := by decide +kernel

private def box30314_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram9_left.bind (run row30314Orientation.signs 32 0x43212130312032104298219882b632b6b294819491843184b2636392438281524251321063984398429893a782b631b5b2948294b1942194425154b8b498b398a3984298))).map Grid.toRows)
private def box30314_13_gram10_run0 : Option (Grid 12) := box30314_13_gram10_run0Rows.map Grid.ofRows
private theorem box30314_13_gram10_run0_eq : (box30314_13_gram9_left.bind (run row30314Orientation.signs 32 0x43212130312032104298219882b632b6b294819491843184b2636392438281524251321063984398429893a782b631b5b2948294b1942194425154b8b498b398a3984298)) = box30314_13_gram10_run0 := by decide +kernel

private def box30314_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram10_run0.bind (run row30314Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box30314_13_gram10_run32 : Option (Grid 12) := box30314_13_gram10_run32Rows.map Grid.ofRows
private theorem box30314_13_gram10_run32_eq : (box30314_13_gram10_run0.bind (run row30314Orientation.signs 2 0x43212130)) = box30314_13_gram10_run32 := by decide +kernel

private theorem box30314_13_gram10_run : box30314_13_gram9_left.bind (run row30314Orientation.signs 34 0x43212130312032104298219882b632b6b294819491843184b2636392438281524251321063984398429893a782b631b5b2948294b1942194425154b8b498b398a3984298) = box30314_13_gram10_run32 :=
  run_from_eq row30314Orientation.signs 32 2 0x43212130312032104298219882b632b6b294819491843184b2636392438281524251321063984398429893a782b631b5b2948294b1942194425154b8b498b398a3984298 box30314_13_gram10_run0_eq (box30314_13_gram10_run32_eq)

def box30314_13_gram10 : Tree 12 := .close 34 0x43212130312032104298219882b632b6b294819491843184b2636392438281524251321063984398429893a782b631b5b2948294b1942194425154b8b498b398a3984298
private theorem box30314_13_gram10_checked : box30314_13_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box30314_13_gram10_run (by decide +kernel)

private def box30314_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram9_right.bind (run row30314Orientation.signs 26 0x432131203210439842983198219893a782b6b2948294819491849182815242513120321054b8b498a39842983195218582948194))).map Grid.toRows)
private def box30314_13_gram11_run0 : Option (Grid 12) := box30314_13_gram11_run0Rows.map Grid.ofRows
private theorem box30314_13_gram11_run0_eq : (box30314_13_gram9_right.bind (run row30314Orientation.signs 26 0x432131203210439842983198219893a782b6b2948294819491849182815242513120321054b8b498a39842983195218582948194)) = box30314_13_gram11_run0 := by decide +kernel

private theorem box30314_13_gram11_run : box30314_13_gram9_right.bind (run row30314Orientation.signs 26 0x432131203210439842983198219893a782b6b2948294819491849182815242513120321054b8b498a39842983195218582948194) = box30314_13_gram11_run0 :=
  box30314_13_gram11_run0_eq

def box30314_13_gram11 : Tree 12 := .close 26 0x432131203210439842983198219893a782b6b2948294819491849182815242513120321054b8b498a39842983195218582948194
private theorem box30314_13_gram11_checked : box30314_13_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box30314_13_gram11_run (by decide +kernel)

def box30314_13_gram9 : Tree 12 := .split 23 0x82b6b29482944251312032102194425142a6b29696a42194425143b964b893a753a742a686a975a964a954a9a398 8 9 (81510826731528) box30314_13_gram10 box30314_13_gram11
private theorem box30314_13_gram9_checked : box30314_13_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box30314_13_gram9_run box30314_13_gram9_left_eq box30314_13_gram9_right_eq box30314_13_gram10_checked box30314_13_gram11_checked

def box30314_13_gram7 : Tree 12 := .split 4 0x54b863a8b498a398 9 10 (94777452432205) box30314_13_gram8 box30314_13_gram9
private theorem box30314_13_gram7_checked : box30314_13_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_13_gram7_run box30314_13_gram7_left_eq box30314_13_gram7_right_eq box30314_13_gram8_checked box30314_13_gram9_checked

private def box30314_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram6_right.bind (run row30314Orientation.signs 32 0x928192313120321031a882b62185918481528251b29882b621858152b29882b682513120b298815282513210218582942194425131202194425142a6b2962194425196b864b893a782a642a686a964b854b8b498a39821988194))).map Grid.toRows)
private def box30314_13_gram12_run0 : Option (Grid 12) := box30314_13_gram12_run0Rows.map Grid.ofRows
private theorem box30314_13_gram12_run0_eq : (box30314_13_gram6_right.bind (run row30314Orientation.signs 32 0x928192313120321031a882b62185918481528251b29882b621858152b29882b682513120b298815282513210218582942194425131202194425142a6b2962194425196b864b893a782a642a686a964b854b8b498a39821988194)) = box30314_13_gram12_run0 := by decide +kernel

private def box30314_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram12_run0.bind (run row30314Orientation.signs 13 0x928192313120321031a882b62185918481528251b29882b62185))).map Grid.toRows)
private def box30314_13_gram12_run32 : Option (Grid 12) := box30314_13_gram12_run32Rows.map Grid.ofRows
private theorem box30314_13_gram12_run32_eq : (box30314_13_gram12_run0.bind (run row30314Orientation.signs 13 0x928192313120321031a882b62185918481528251b29882b62185)) = box30314_13_gram12_run32 := by decide +kernel

private theorem box30314_13_gram12_run : box30314_13_gram6_right.bind (run row30314Orientation.signs 45 0x928192313120321031a882b62185918481528251b29882b621858152b29882b682513120b298815282513210218582942194425131202194425142a6b2962194425196b864b893a782a642a686a964b854b8b498a39821988194) = box30314_13_gram12_run32 :=
  run_from_eq row30314Orientation.signs 32 13 0x928192313120321031a882b62185918481528251b29882b621858152b29882b682513120b298815282513210218582942194425131202194425142a6b2962194425196b864b893a782a642a686a964b854b8b498a39821988194 box30314_13_gram12_run0_eq (box30314_13_gram12_run32_eq)

def box30314_13_gram12 : Tree 12 := .close 45 0x928192313120321031a882b62185918481528251b29882b621858152b29882b682513120b298815282513210218582942194425131202194425142a6b2962194425196b864b893a782a642a686a964b854b8b498a39821988194
private theorem box30314_13_gram12_checked : box30314_13_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_13_gram12_run (by decide +kernel)

def box30314_13_gram6 : Tree 12 := .split 8 0x64b882a642b986a975a964a921a9b296 8 9 (92276533657368) box30314_13_gram7 box30314_13_gram12
private theorem box30314_13_gram6_checked : box30314_13_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_13_gram6_run box30314_13_gram6_left_eq box30314_13_gram6_right_eq box30314_13_gram7_checked box30314_13_gram12_checked

def box30314_13_gram4 : Tree 12 := .split 2 0x86a98295 9 10 (73746222335493) box30314_13_gram5 box30314_13_gram6
private theorem box30314_13_gram4_checked : box30314_13_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_13_gram4_run box30314_13_gram4_left_eq box30314_13_gram4_right_eq box30314_13_gram5_checked box30314_13_gram6_checked

def box30314_13_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (70745119805688) box30314_13_gram3 box30314_13_gram4
private theorem box30314_13_gram2_checked : box30314_13_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_13_gram2_run box30314_13_gram2_left_eq box30314_13_gram2_right_eq box30314_13_gram3_checked box30314_13_gram4_checked

private def box30314_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram1_right.bind (run row30314Orientation.signs 23 0x6592549292a5a19591a4a496539742a6a29696a4a96464b893a782a6a296b19442b986a964a9a398a39796a491a4))).map Grid.toRows)
private def box30314_13_gram13_run0 : Option (Grid 12) := box30314_13_gram13_run0Rows.map Grid.ofRows
private theorem box30314_13_gram13_run0_eq : (box30314_13_gram1_right.bind (run row30314Orientation.signs 23 0x6592549292a5a19591a4a496539742a6a29696a4a96464b893a782a6a296b19442b986a964a9a398a39796a491a4)) = box30314_13_gram13_run0 := by decide +kernel

private theorem box30314_13_gram13_run : box30314_13_gram1_right.bind (run row30314Orientation.signs 23 0x6592549292a5a19591a4a496539742a6a29696a4a96464b893a782a6a296b19442b986a964a9a398a39796a491a4) = box30314_13_gram13_run0 :=
  box30314_13_gram13_run0_eq

private def box30314_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram13_run0 0 0 8 9 (70745119805688) false).map Grid.toRows)
private def box30314_13_gram13_left : Option (Grid 12) := box30314_13_gram13_leftRows.map Grid.ofRows
private theorem box30314_13_gram13_left_eq : splitChild? row30314Orientation.signs box30314_13_gram13_run0 0 0 8 9 (70745119805688) false = box30314_13_gram13_left := by decide +kernel

private def box30314_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram13_run0 0 0 8 9 (70745119805688) true).map Grid.toRows)
private def box30314_13_gram13_right : Option (Grid 12) := box30314_13_gram13_rightRows.map Grid.ofRows
private theorem box30314_13_gram13_right_eq : splitChild? row30314Orientation.signs box30314_13_gram13_run0 0 0 8 9 (70745119805688) true = box30314_13_gram13_right := by decide +kernel

private def box30314_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram13_left.bind (run row30314Orientation.signs 2 0xb984b498))).map Grid.toRows)
private def box30314_13_gram14_run0 : Option (Grid 12) := box30314_13_gram14_run0Rows.map Grid.ofRows
private theorem box30314_13_gram14_run0_eq : (box30314_13_gram13_left.bind (run row30314Orientation.signs 2 0xb984b498)) = box30314_13_gram14_run0 := by decide +kernel

private theorem box30314_13_gram14_run : box30314_13_gram13_left.bind (run row30314Orientation.signs 2 0xb984b498) = box30314_13_gram14_run0 :=
  box30314_13_gram14_run0_eq

def box30314_13_gram14 : Tree 12 := .close 2 0xb984b498
private theorem box30314_13_gram14_checked : box30314_13_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box30314_13_gram14_run (by decide +kernel)

private def box30314_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram13_right.bind (run row30314Orientation.signs 32 0x321031a881a6329696a4a164615265323120321031ba53a965b864b863a893a7a496ba86b1a4619421946184a964425186a964b8ba98a398539821988296829586948194))).map Grid.toRows)
private def box30314_13_gram15_run0 : Option (Grid 12) := box30314_13_gram15_run0Rows.map Grid.ofRows
private theorem box30314_13_gram15_run0_eq : (box30314_13_gram13_right.bind (run row30314Orientation.signs 32 0x321031a881a6329696a4a164615265323120321031ba53a965b864b863a893a7a496ba86b1a4619421946184a964425186a964b8ba98a398539821988296829586948194)) = box30314_13_gram15_run0 := by decide +kernel

private def box30314_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram15_run0.bind (run row30314Orientation.signs 2 0x321031a8))).map Grid.toRows)
private def box30314_13_gram15_run32 : Option (Grid 12) := box30314_13_gram15_run32Rows.map Grid.ofRows
private theorem box30314_13_gram15_run32_eq : (box30314_13_gram15_run0.bind (run row30314Orientation.signs 2 0x321031a8)) = box30314_13_gram15_run32 := by decide +kernel

private theorem box30314_13_gram15_run : box30314_13_gram13_right.bind (run row30314Orientation.signs 34 0x321031a881a6329696a4a164615265323120321031ba53a965b864b863a893a7a496ba86b1a4619421946184a964425186a964b8ba98a398539821988296829586948194) = box30314_13_gram15_run32 :=
  run_from_eq row30314Orientation.signs 32 2 0x321031a881a6329696a4a164615265323120321031ba53a965b864b863a893a7a496ba86b1a4619421946184a964425186a964b8ba98a398539821988296829586948194 box30314_13_gram15_run0_eq (box30314_13_gram15_run32_eq)

def box30314_13_gram15 : Tree 12 := .close 34 0x321031a881a6329696a4a164615265323120321031ba53a965b864b863a893a7a496ba86b1a4619421946184a964425186a964b8ba98a398539821988296829586948194
private theorem box30314_13_gram15_checked : box30314_13_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box30314_13_gram15_run (by decide +kernel)

def box30314_13_gram13 : Tree 12 := .split 23 0x6592549292a5a19591a4a496539742a6a29696a4a96464b893a782a6a296b19442b986a964a9a398a39796a491a4 8 9 (70745119805688) box30314_13_gram14 box30314_13_gram15
private theorem box30314_13_gram13_checked : box30314_13_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_13_gram13_run box30314_13_gram13_left_eq box30314_13_gram13_right_eq box30314_13_gram14_checked box30314_13_gram15_checked

def box30314_13_gram1 : Tree 12 := .split 1 0xb498 9 10 (115808682528918) box30314_13_gram2 box30314_13_gram13
private theorem box30314_13_gram1_checked : box30314_13_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_13_gram1_run box30314_13_gram1_left_eq box30314_13_gram1_right_eq box30314_13_gram2_checked box30314_13_gram13_checked

private def box30314_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram0_right.bind (run row30314Orientation.signs 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185))).map Grid.toRows)
private def box30314_13_gram16_run0 : Option (Grid 12) := box30314_13_gram16_run0Rows.map Grid.ofRows
private theorem box30314_13_gram16_run0_eq : (box30314_13_gram0_right.bind (run row30314Orientation.signs 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185)) = box30314_13_gram16_run0 := by decide +kernel

private theorem box30314_13_gram16_run : box30314_13_gram0_right.bind (run row30314Orientation.signs 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185) = box30314_13_gram16_run0 :=
  box30314_13_gram16_run0_eq

private def box30314_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram16_run0 0 0 9 10 (80904246345137) false).map Grid.toRows)
private def box30314_13_gram16_left : Option (Grid 12) := box30314_13_gram16_leftRows.map Grid.ofRows
private theorem box30314_13_gram16_left_eq : splitChild? row30314Orientation.signs box30314_13_gram16_run0 0 0 9 10 (80904246345137) false = box30314_13_gram16_left := by decide +kernel

private def box30314_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_13_gram16_run0 0 0 9 10 (80904246345137) true).map Grid.toRows)
private def box30314_13_gram16_right : Option (Grid 12) := box30314_13_gram16_rightRows.map Grid.ofRows
private theorem box30314_13_gram16_right_eq : splitChild? row30314Orientation.signs box30314_13_gram16_run0 0 0 9 10 (80904246345137) true = box30314_13_gram16_right := by decide +kernel

private def box30314_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram16_left.bind (run row30314Orientation.signs 6 0x91848152825121a991a591a4))).map Grid.toRows)
private def box30314_13_gram17_run0 : Option (Grid 12) := box30314_13_gram17_run0Rows.map Grid.ofRows
private theorem box30314_13_gram17_run0_eq : (box30314_13_gram16_left.bind (run row30314Orientation.signs 6 0x91848152825121a991a591a4)) = box30314_13_gram17_run0 := by decide +kernel

private theorem box30314_13_gram17_run : box30314_13_gram16_left.bind (run row30314Orientation.signs 6 0x91848152825121a991a591a4) = box30314_13_gram17_run0 :=
  box30314_13_gram17_run0_eq

def box30314_13_gram17 : Tree 12 := .close 6 0x91848152825121a991a591a4
private theorem box30314_13_gram17_checked : box30314_13_gram17.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box30314_13_gram17_run (by decide +kernel)

private def box30314_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_13_gram16_right.bind (run row30314Orientation.signs 21 0x61526532321063a861a853a7658761872187827672a5a295319571857184618487a375a3a98386a9a398))).map Grid.toRows)
private def box30314_13_gram18_run0 : Option (Grid 12) := box30314_13_gram18_run0Rows.map Grid.ofRows
private theorem box30314_13_gram18_run0_eq : (box30314_13_gram16_right.bind (run row30314Orientation.signs 21 0x61526532321063a861a853a7658761872187827672a5a295319571857184618487a375a3a98386a9a398)) = box30314_13_gram18_run0 := by decide +kernel

private theorem box30314_13_gram18_run : box30314_13_gram16_right.bind (run row30314Orientation.signs 21 0x61526532321063a861a853a7658761872187827672a5a295319571857184618487a375a3a98386a9a398) = box30314_13_gram18_run0 :=
  box30314_13_gram18_run0_eq

def box30314_13_gram18 : Tree 12 := .close 21 0x61526532321063a861a853a7658761872187827672a5a295319571857184618487a375a3a98386a9a398
private theorem box30314_13_gram18_checked : box30314_13_gram18.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box30314_13_gram18_run (by decide +kernel)

def box30314_13_gram16 : Tree 12 := .split 15 0x829364b831a8b49893858194985353a7719586a97598a398539882959185 9 10 (80904246345137) box30314_13_gram17 box30314_13_gram18
private theorem box30314_13_gram16_checked : box30314_13_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_13_gram16_run box30314_13_gram16_left_eq box30314_13_gram16_right_eq box30314_13_gram17_checked box30314_13_gram18_checked

def box30314_13_gram0 : Tree 12 := .split 1 0x54a1 8 9 (113807947509048) box30314_13_gram1 box30314_13_gram16
private theorem box30314_13_gram0_checked : box30314_13_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_13_start = true :=
  Tree.checkToFrom_split_eq box30314_13_gram0_run box30314_13_gram0_left_eq box30314_13_gram0_right_eq box30314_13_gram1_checked box30314_13_gram16_checked

def box30314_13 : CoherenceTree 12 := .box box30314_13_gram0

theorem box30314_13_checked : box30314_13.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30314_13_gram0)
    box30314_13_start_eq box30314_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
