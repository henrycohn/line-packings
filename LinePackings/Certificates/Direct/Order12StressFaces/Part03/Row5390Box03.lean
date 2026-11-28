module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5390_3_start : Option (Grid 12) := box5390_3_startRows.map Grid.ofRows
private theorem box5390_3_start_eq : (some (angleStart row5390Pattern row5390Cuts (206373934487043, 206743370393976))) = box5390_3_start := by decide +kernel

private def box5390_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_start.bind (run row5390Orientation.signs 8 0x65a7762060323261321021303261213032102130321076b332612130321085bab7a8b1635163a192326121303210))).map Grid.toRows)
private def box5390_3_gram0_run0 : Option (Grid 12) := box5390_3_gram0_run0Rows.map Grid.ofRows
private theorem box5390_3_gram0_run0_eq : (box5390_3_start.bind (run row5390Orientation.signs 8 0x65a7762060323261321021303261213032102130321076b332612130321085bab7a8b1635163a192326121303210)) = box5390_3_gram0_run0 := by decide +kernel

private def box5390_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram0_run0.bind (run row5390Orientation.signs 8 0x65a7762060323261321021303261213032102130321076b3326121303210))).map Grid.toRows)
private def box5390_3_gram0_run8 : Option (Grid 12) := box5390_3_gram0_run8Rows.map Grid.ofRows
private theorem box5390_3_gram0_run8_eq : (box5390_3_gram0_run0.bind (run row5390Orientation.signs 8 0x65a7762060323261321021303261213032102130321076b3326121303210)) = box5390_3_gram0_run8 := by decide +kernel

private def box5390_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram0_run8.bind (run row5390Orientation.signs 7 0x65a7762060323261321021303261))).map Grid.toRows)
private def box5390_3_gram0_run16 : Option (Grid 12) := box5390_3_gram0_run16Rows.map Grid.ofRows
private theorem box5390_3_gram0_run16_eq : (box5390_3_gram0_run8.bind (run row5390Orientation.signs 7 0x65a7762060323261321021303261)) = box5390_3_gram0_run16 := by decide +kernel

private theorem box5390_3_gram0_run : box5390_3_start.bind (run row5390Orientation.signs 23 0x65a7762060323261321021303261213032102130321076b332612130321085bab7a8b1635163a192326121303210) = box5390_3_gram0_run16 :=
  run_from_eq row5390Orientation.signs 8 15 0x65a7762060323261321021303261213032102130321076b332612130321085bab7a8b1635163a192326121303210 box5390_3_gram0_run0_eq (run_from_eq row5390Orientation.signs 8 7 0x65a7762060323261321021303261213032102130321076b3326121303210 box5390_3_gram0_run8_eq (box5390_3_gram0_run16_eq))

private def box5390_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_3_gram0_run16 0 0 5 6 (111875294611104) false).map Grid.toRows)
private def box5390_3_gram0_left : Option (Grid 12) := box5390_3_gram0_leftRows.map Grid.ofRows
private theorem box5390_3_gram0_left_eq : splitChild? row5390Orientation.signs box5390_3_gram0_run16 0 0 5 6 (111875294611104) false = box5390_3_gram0_left := by decide +kernel

private def box5390_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_3_gram0_run16 0 0 5 6 (111875294611104) true).map Grid.toRows)
private def box5390_3_gram0_right : Option (Grid 12) := box5390_3_gram0_rightRows.map Grid.ofRows
private theorem box5390_3_gram0_right_eq : splitChild? row5390Orientation.signs box5390_3_gram0_run16 0 0 5 6 (111875294611104) true = box5390_3_gram0_right := by decide +kernel

private def box5390_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram0_left.bind (run row5390Orientation.signs 8 0x7620321060322130321021303210213082b532b5b265))).map Grid.toRows)
private def box5390_3_gram1_run0 : Option (Grid 12) := box5390_3_gram1_run0Rows.map Grid.ofRows
private theorem box5390_3_gram1_run0_eq : (box5390_3_gram0_left.bind (run row5390Orientation.signs 8 0x7620321060322130321021303210213082b532b5b265)) = box5390_3_gram1_run0 := by decide +kernel

private def box5390_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram1_run0.bind (run row5390Orientation.signs 3 0x762032106032))).map Grid.toRows)
private def box5390_3_gram1_run8 : Option (Grid 12) := box5390_3_gram1_run8Rows.map Grid.ofRows
private theorem box5390_3_gram1_run8_eq : (box5390_3_gram1_run0.bind (run row5390Orientation.signs 3 0x762032106032)) = box5390_3_gram1_run8 := by decide +kernel

private theorem box5390_3_gram1_run : box5390_3_gram0_left.bind (run row5390Orientation.signs 11 0x7620321060322130321021303210213082b532b5b265) = box5390_3_gram1_run8 :=
  run_from_eq row5390Orientation.signs 8 3 0x7620321060322130321021303210213082b532b5b265 box5390_3_gram1_run0_eq (box5390_3_gram1_run8_eq)

private def box5390_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_3_gram1_run8 0 0 6 7 (111847412971612) false).map Grid.toRows)
private def box5390_3_gram1_left : Option (Grid 12) := box5390_3_gram1_leftRows.map Grid.ofRows
private theorem box5390_3_gram1_left_eq : splitChild? row5390Orientation.signs box5390_3_gram1_run8 0 0 6 7 (111847412971612) false = box5390_3_gram1_left := by decide +kernel

private def box5390_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_3_gram1_run8 0 0 6 7 (111847412971612) true).map Grid.toRows)
private def box5390_3_gram1_right : Option (Grid 12) := box5390_3_gram1_rightRows.map Grid.ofRows
private theorem box5390_3_gram1_right_eq : splitChild? row5390Orientation.signs box5390_3_gram1_run8 0 0 6 7 (111847412971612) true = box5390_3_gram1_right := by decide +kernel

private def box5390_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram1_left.bind (run row5390Orientation.signs 1 0x8276))).map Grid.toRows)
private def box5390_3_gram2_run0 : Option (Grid 12) := box5390_3_gram2_run0Rows.map Grid.ofRows
private theorem box5390_3_gram2_run0_eq : (box5390_3_gram1_left.bind (run row5390Orientation.signs 1 0x8276)) = box5390_3_gram2_run0 := by decide +kernel

private theorem box5390_3_gram2_run : box5390_3_gram1_left.bind (run row5390Orientation.signs 1 0x8276) = box5390_3_gram2_run0 :=
  box5390_3_gram2_run0_eq

private def box5390_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_3_gram2_run0 0 0 5 6 (66510948041942) false).map Grid.toRows)
private def box5390_3_gram2_left : Option (Grid 12) := box5390_3_gram2_leftRows.map Grid.ofRows
private theorem box5390_3_gram2_left_eq : splitChild? row5390Orientation.signs box5390_3_gram2_run0 0 0 5 6 (66510948041942) false = box5390_3_gram2_left := by decide +kernel

private def box5390_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_3_gram2_run0 0 0 5 6 (66510948041942) true).map Grid.toRows)
private def box5390_3_gram2_right : Option (Grid 12) := box5390_3_gram2_rightRows.map Grid.ofRows
private theorem box5390_3_gram2_right_eq : splitChild? row5390Orientation.signs box5390_3_gram2_run0 0 0 5 6 (66510948041942) true = box5390_3_gram2_right := by decide +kernel

private def box5390_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram2_left.bind (run row5390Orientation.signs 3 0xb35232b5b265))).map Grid.toRows)
private def box5390_3_gram3_run0 : Option (Grid 12) := box5390_3_gram3_run0Rows.map Grid.ofRows
private theorem box5390_3_gram3_run0_eq : (box5390_3_gram2_left.bind (run row5390Orientation.signs 3 0xb35232b5b265)) = box5390_3_gram3_run0 := by decide +kernel

private theorem box5390_3_gram3_run : box5390_3_gram2_left.bind (run row5390Orientation.signs 3 0xb35232b5b265) = box5390_3_gram3_run0 :=
  box5390_3_gram3_run0_eq

def box5390_3_gram3 : Tree 12 := .close 3 0xb35232b5b265
private theorem box5390_3_gram3_checked : box5390_3_gram3.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box5390_3_gram3_run (by decide +kernel)

private def box5390_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram2_right.bind (run row5390Orientation.signs 8 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253a153536251629561213032b5b2655162))).map Grid.toRows)
private def box5390_3_gram4_run0 : Option (Grid 12) := box5390_3_gram4_run0Rows.map Grid.ofRows
private theorem box5390_3_gram4_run0_eq : (box5390_3_gram2_right.bind (run row5390Orientation.signs 8 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253a153536251629561213032b5b2655162)) = box5390_3_gram4_run0 := by decide +kernel

private def box5390_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram4_run0.bind (run row5390Orientation.signs 8 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253))).map Grid.toRows)
private def box5390_3_gram4_run8 : Option (Grid 12) := box5390_3_gram4_run8Rows.map Grid.ofRows
private theorem box5390_3_gram4_run8_eq : (box5390_3_gram4_run0.bind (run row5390Orientation.signs 8 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253)) = box5390_3_gram4_run8 := by decide +kernel

private def box5390_3_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram4_run8.bind (run row5390Orientation.signs 8 0xa1b8b1a88194a173a1537153a3b281a25362b1625162))).map Grid.toRows)
private def box5390_3_gram4_run16 : Option (Grid 12) := box5390_3_gram4_run16Rows.map Grid.ofRows
private theorem box5390_3_gram4_run16_eq : (box5390_3_gram4_run8.bind (run row5390Orientation.signs 8 0xa1b8b1a88194a173a1537153a3b281a25362b1625162)) = box5390_3_gram4_run16 := by decide +kernel

private def box5390_3_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram4_run16.bind (run row5390Orientation.signs 3 0xa1b8b1a88194))).map Grid.toRows)
private def box5390_3_gram4_run24 : Option (Grid 12) := box5390_3_gram4_run24Rows.map Grid.ofRows
private theorem box5390_3_gram4_run24_eq : (box5390_3_gram4_run16.bind (run row5390Orientation.signs 3 0xa1b8b1a88194)) = box5390_3_gram4_run24 := by decide +kernel

private theorem box5390_3_gram4_run : box5390_3_gram2_right.bind (run row5390Orientation.signs 27 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253a153536251629561213032b5b2655162) = box5390_3_gram4_run24 :=
  run_from_eq row5390Orientation.signs 8 19 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253a153536251629561213032b5b2655162 box5390_3_gram4_run0_eq (run_from_eq row5390Orientation.signs 8 11 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253 box5390_3_gram4_run8_eq (run_from_eq row5390Orientation.signs 8 3 0xa1b8b1a88194a173a1537153a3b281a25362b1625162 box5390_3_gram4_run16_eq (box5390_3_gram4_run24_eq)))

def box5390_3_gram4 : Tree 12 := .close 27 0xa1b8b1a88194a173a1537153a3b281a25362b162516298212130321082ba32b5a2959165b253a153536251629561213032b5b2655162
private theorem box5390_3_gram4_checked : box5390_3_gram4.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box5390_3_gram4_run (by decide +kernel)

def box5390_3_gram2 : Tree 12 := .split 1 0x8276 5 6 (66510948041942) box5390_3_gram3 box5390_3_gram4
private theorem box5390_3_gram2_checked : box5390_3_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5390_3_gram2_run box5390_3_gram2_left_eq box5390_3_gram2_right_eq box5390_3_gram3_checked box5390_3_gram4_checked

private def box5390_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram1_right.bind (run row5390Orientation.signs 8 0x82b6827686728621213082b532b581628576b27682768672))).map Grid.toRows)
private def box5390_3_gram5_run0 : Option (Grid 12) := box5390_3_gram5_run0Rows.map Grid.ofRows
private theorem box5390_3_gram5_run0_eq : (box5390_3_gram1_right.bind (run row5390Orientation.signs 8 0x82b6827686728621213082b532b581628576b27682768672)) = box5390_3_gram5_run0 := by decide +kernel

private def box5390_3_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram5_run0.bind (run row5390Orientation.signs 4 0x82b6827686728621))).map Grid.toRows)
private def box5390_3_gram5_run8 : Option (Grid 12) := box5390_3_gram5_run8Rows.map Grid.ofRows
private theorem box5390_3_gram5_run8_eq : (box5390_3_gram5_run0.bind (run row5390Orientation.signs 4 0x82b6827686728621)) = box5390_3_gram5_run8 := by decide +kernel

private theorem box5390_3_gram5_run : box5390_3_gram1_right.bind (run row5390Orientation.signs 12 0x82b6827686728621213082b532b581628576b27682768672) = box5390_3_gram5_run8 :=
  run_from_eq row5390Orientation.signs 8 4 0x82b6827686728621213082b532b581628576b27682768672 box5390_3_gram5_run0_eq (box5390_3_gram5_run8_eq)

def box5390_3_gram5 : Tree 12 := .close 12 0x82b6827686728621213082b532b581628576b27682768672
private theorem box5390_3_gram5_checked : box5390_3_gram5.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box5390_3_gram5_run (by decide +kernel)

def box5390_3_gram1 : Tree 12 := .split 11 0x7620321060322130321021303210213082b532b5b265 6 7 (111847412971612) box5390_3_gram2 box5390_3_gram5
private theorem box5390_3_gram1_checked : box5390_3_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5390_3_gram1_run box5390_3_gram1_left_eq box5390_3_gram1_right_eq box5390_3_gram2_checked box5390_3_gram5_checked

private def box5390_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram0_right.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a0529561513065a797a5a295936595637653516250626052))).map Grid.toRows)
private def box5390_3_gram6_run0 : Option (Grid 12) := box5390_3_gram6_run0Rows.map Grid.ofRows
private theorem box5390_3_gram6_run0_eq : (box5390_3_gram0_right.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a0529561513065a797a5a295936595637653516250626052)) = box5390_3_gram6_run0 := by decide +kernel

private def box5390_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram6_run0.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a0529561513065a7))).map Grid.toRows)
private def box5390_3_gram6_run8 : Option (Grid 12) := box5390_3_gram6_run8Rows.map Grid.ofRows
private theorem box5390_3_gram6_run8_eq : (box5390_3_gram6_run0.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a0529561513065a7)) = box5390_3_gram6_run8 := by decide +kernel

private def box5390_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_3_gram6_run8.bind (run row5390Orientation.signs 2 0xa095a075))).map Grid.toRows)
private def box5390_3_gram6_run16 : Option (Grid 12) := box5390_3_gram6_run16Rows.map Grid.ofRows
private theorem box5390_3_gram6_run16_eq : (box5390_3_gram6_run8.bind (run row5390Orientation.signs 2 0xa095a075)) = box5390_3_gram6_run16 := by decide +kernel

private theorem box5390_3_gram6_run : box5390_3_gram0_right.bind (run row5390Orientation.signs 18 0xa095a0759075976590635062a0529561513065a797a5a295936595637653516250626052) = box5390_3_gram6_run16 :=
  run_from_eq row5390Orientation.signs 8 10 0xa095a0759075976590635062a0529561513065a797a5a295936595637653516250626052 box5390_3_gram6_run0_eq (run_from_eq row5390Orientation.signs 8 2 0xa095a0759075976590635062a0529561513065a7 box5390_3_gram6_run8_eq (box5390_3_gram6_run16_eq))

def box5390_3_gram6 : Tree 12 := .close 18 0xa095a0759075976590635062a0529561513065a797a5a295936595637653516250626052
private theorem box5390_3_gram6_checked : box5390_3_gram6.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_3_gram6_run (by decide +kernel)

def box5390_3_gram0 : Tree 12 := .split 23 0x65a7762060323261321021303261213032102130321076b332612130321085bab7a8b1635163a192326121303210 5 6 (111875294611104) box5390_3_gram1 box5390_3_gram6
private theorem box5390_3_gram0_checked : box5390_3_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_3_start = true :=
  Tree.checkToFrom_split_eq box5390_3_gram0_run box5390_3_gram0_left_eq box5390_3_gram0_right_eq box5390_3_gram1_checked box5390_3_gram6_checked

def box5390_3 : CoherenceTree 12 := .box box5390_3_gram0

theorem box5390_3_checked : box5390_3.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5390_3_gram0)
    box5390_3_start_eq box5390_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
