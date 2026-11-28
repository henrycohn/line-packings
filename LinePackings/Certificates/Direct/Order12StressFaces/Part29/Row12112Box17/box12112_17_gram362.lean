module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram361_left.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_17_gram362_run0 : Option (Grid 12) := box12112_17_gram362_run0Rows.map Grid.ofRows
private theorem box12112_17_gram362_run0_eq : (box12112_17_gram361_left.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_17_gram362_run0 := by decide +kernel

private theorem box12112_17_gram362_run : box12112_17_gram361_left.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_17_gram362_run0 :=
  box12112_17_gram362_run0_eq

private def box12112_17_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram362_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram362_left : Option (Grid 12) := box12112_17_gram362_leftRows.map Grid.ofRows
private theorem box12112_17_gram362_left_eq : splitChild? row12112Orientation.signs box12112_17_gram362_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram362_left := by decide +kernel

private def box12112_17_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram362_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram362_right : Option (Grid 12) := box12112_17_gram362_rightRows.map Grid.ofRows
private theorem box12112_17_gram362_right_eq : splitChild? row12112Orientation.signs box12112_17_gram362_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram362_right := by decide +kernel

private theorem box12112_17_gram363_run : box12112_17_gram362_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram362_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram362_left

private def box12112_17_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram362_left 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram363_left : Option (Grid 12) := box12112_17_gram363_leftRows.map Grid.ofRows
private theorem box12112_17_gram363_left_eq : splitChild? row12112Orientation.signs box12112_17_gram362_left 0 0 2 3 (71331312363068) false = box12112_17_gram363_left := by decide +kernel

private def box12112_17_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram362_left 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram363_right : Option (Grid 12) := box12112_17_gram363_rightRows.map Grid.ofRows
private theorem box12112_17_gram363_right_eq : splitChild? row12112Orientation.signs box12112_17_gram362_left 0 0 2 3 (71331312363068) true = box12112_17_gram363_right := by decide +kernel

private def box12112_17_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram363_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130))).map Grid.toRows)
private def box12112_17_gram364_run0 : Option (Grid 12) := box12112_17_gram364_run0Rows.map Grid.ofRows
private theorem box12112_17_gram364_run0_eq : (box12112_17_gram363_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130)) = box12112_17_gram364_run0 := by decide +kernel

private theorem box12112_17_gram364_run : box12112_17_gram363_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130) = box12112_17_gram364_run0 :=
  box12112_17_gram364_run0_eq

private def box12112_17_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram364_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram364_left : Option (Grid 12) := box12112_17_gram364_leftRows.map Grid.ofRows
private theorem box12112_17_gram364_left_eq : splitChild? row12112Orientation.signs box12112_17_gram364_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram364_left := by decide +kernel

private def box12112_17_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram364_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram364_right : Option (Grid 12) := box12112_17_gram364_rightRows.map Grid.ofRows
private theorem box12112_17_gram364_right_eq : splitChild? row12112Orientation.signs box12112_17_gram364_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram364_right := by decide +kernel

private def box12112_17_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram364_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532))).map Grid.toRows)
private def box12112_17_gram365_run0 : Option (Grid 12) := box12112_17_gram365_run0Rows.map Grid.ofRows
private theorem box12112_17_gram365_run0_eq : (box12112_17_gram364_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532)) = box12112_17_gram365_run0 := by decide +kernel

private theorem box12112_17_gram365_run : box12112_17_gram364_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532) = box12112_17_gram365_run0 :=
  box12112_17_gram365_run0_eq

private def box12112_17_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram365_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram365_left : Option (Grid 12) := box12112_17_gram365_leftRows.map Grid.ofRows
private theorem box12112_17_gram365_left_eq : splitChild? row12112Orientation.signs box12112_17_gram365_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram365_left := by decide +kernel

private def box12112_17_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram365_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram365_right : Option (Grid 12) := box12112_17_gram365_rightRows.map Grid.ofRows
private theorem box12112_17_gram365_right_eq : splitChild? row12112Orientation.signs box12112_17_gram365_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram365_right := by decide +kernel

private def box12112_17_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram365_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132))).map Grid.toRows)
private def box12112_17_gram366_run0 : Option (Grid 12) := box12112_17_gram366_run0Rows.map Grid.ofRows
private theorem box12112_17_gram366_run0_eq : (box12112_17_gram365_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132)) = box12112_17_gram366_run0 := by decide +kernel

private theorem box12112_17_gram366_run : box12112_17_gram365_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132) = box12112_17_gram366_run0 :=
  box12112_17_gram366_run0_eq

def box12112_17_gram366 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132
private theorem box12112_17_gram366_checked : box12112_17_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram365_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram366_run (by decide +kernel)

private def box12112_17_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram365_right.bind (run row12112Orientation.signs 24 0x825151bab1a5a182b132a251b387a8b5b873b863b563b263b387b873b863b372a1947283658253829182518286328132))).map Grid.toRows)
private def box12112_17_gram367_run0 : Option (Grid 12) := box12112_17_gram367_run0Rows.map Grid.ofRows
private theorem box12112_17_gram367_run0_eq : (box12112_17_gram365_right.bind (run row12112Orientation.signs 24 0x825151bab1a5a182b132a251b387a8b5b873b863b563b263b387b873b863b372a1947283658253829182518286328132)) = box12112_17_gram367_run0 := by decide +kernel

private theorem box12112_17_gram367_run : box12112_17_gram365_right.bind (run row12112Orientation.signs 24 0x825151bab1a5a182b132a251b387a8b5b873b863b563b263b387b873b863b372a1947283658253829182518286328132) = box12112_17_gram367_run0 :=
  box12112_17_gram367_run0_eq

def box12112_17_gram367 : Tree 12 := .close 24 0x825151bab1a5a182b132a251b387a8b5b873b863b563b263b387b873b863b372a1947283658253829182518286328132
private theorem box12112_17_gram367_checked : box12112_17_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram365_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram367_run (by decide +kernel)

def box12112_17_gram365 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532 2 8 (-103422215487223) box12112_17_gram366 box12112_17_gram367
private theorem box12112_17_gram365_checked : box12112_17_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram365_run box12112_17_gram365_left_eq box12112_17_gram365_right_eq box12112_17_gram366_checked box12112_17_gram367_checked

private def box12112_17_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram364_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b376b165768376326132))).map Grid.toRows)
private def box12112_17_gram368_run0 : Option (Grid 12) := box12112_17_gram368_run0Rows.map Grid.ofRows
private theorem box12112_17_gram368_run0_eq : (box12112_17_gram364_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b376b165768376326132)) = box12112_17_gram368_run0 := by decide +kernel

private theorem box12112_17_gram368_run : box12112_17_gram364_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b376b165768376326132) = box12112_17_gram368_run0 :=
  box12112_17_gram368_run0_eq

private def box12112_17_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram368_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram368_left : Option (Grid 12) := box12112_17_gram368_leftRows.map Grid.ofRows
private theorem box12112_17_gram368_left_eq : splitChild? row12112Orientation.signs box12112_17_gram368_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram368_left := by decide +kernel

private def box12112_17_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram368_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram368_right : Option (Grid 12) := box12112_17_gram368_rightRows.map Grid.ofRows
private theorem box12112_17_gram368_right_eq : splitChild? row12112Orientation.signs box12112_17_gram368_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram368_right := by decide +kernel

private def box12112_17_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram368_left.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b372b132a251a8b5b873b863b563b263b3726532a1947283b263538291825182b37286328132))).map Grid.toRows)
private def box12112_17_gram369_run0 : Option (Grid 12) := box12112_17_gram369_run0Rows.map Grid.ofRows
private theorem box12112_17_gram369_run0_eq : (box12112_17_gram368_left.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b372b132a251a8b5b873b863b563b263b3726532a1947283b263538291825182b37286328132)) = box12112_17_gram369_run0 := by decide +kernel

private theorem box12112_17_gram369_run : box12112_17_gram368_left.bind (run row12112Orientation.signs 24 0x825151bab1a5b563a182b372b132a251a8b5b873b863b563b263b3726532a1947283b263538291825182b37286328132) = box12112_17_gram369_run0 :=
  box12112_17_gram369_run0_eq

def box12112_17_gram369 : Tree 12 := .close 24 0x825151bab1a5b563a182b372b132a251a8b5b873b863b563b263b3726532a1947283b263538291825182b37286328132
private theorem box12112_17_gram369_checked : box12112_17_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram369_run (by decide +kernel)

private def box12112_17_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram368_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_17_gram370_run0 : Option (Grid 12) := box12112_17_gram370_run0Rows.map Grid.ofRows
private theorem box12112_17_gram370_run0_eq : (box12112_17_gram368_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_17_gram370_run0 := by decide +kernel

private theorem box12112_17_gram370_run : box12112_17_gram368_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_17_gram370_run0 :=
  box12112_17_gram370_run0_eq

def box12112_17_gram370 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_17_gram370_checked : box12112_17_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram370_run (by decide +kernel)

def box12112_17_gram368 : Tree 12 := .split 10 0xb263b372b263b372b263b376b165768376326132 2 8 (-103422215487223) box12112_17_gram369 box12112_17_gram370
private theorem box12112_17_gram368_checked : box12112_17_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram368_run box12112_17_gram368_left_eq box12112_17_gram368_right_eq box12112_17_gram369_checked box12112_17_gram370_checked

def box12112_17_gram364 : Tree 12 := .split 6 0x728386528152653251322130 3 6 (-19427885268775) box12112_17_gram365 box12112_17_gram368
private theorem box12112_17_gram364_checked : box12112_17_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram364_run box12112_17_gram364_left_eq box12112_17_gram364_right_eq box12112_17_gram365_checked box12112_17_gram368_checked

private def box12112_17_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram363_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_17_gram371_run0 : Option (Grid 12) := box12112_17_gram371_run0Rows.map Grid.ofRows
private theorem box12112_17_gram371_run0_eq : (box12112_17_gram363_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_17_gram371_run0 := by decide +kernel

private theorem box12112_17_gram371_run : box12112_17_gram363_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_17_gram371_run0 :=
  box12112_17_gram371_run0_eq

private def box12112_17_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram371_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram371_left : Option (Grid 12) := box12112_17_gram371_leftRows.map Grid.ofRows
private theorem box12112_17_gram371_left_eq : splitChild? row12112Orientation.signs box12112_17_gram371_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram371_left := by decide +kernel

private def box12112_17_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram371_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram371_right : Option (Grid 12) := box12112_17_gram371_rightRows.map Grid.ofRows
private theorem box12112_17_gram371_right_eq : splitChild? row12112Orientation.signs box12112_17_gram371_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram371_right := by decide +kernel

private def box12112_17_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram371_left.bind (run row12112Orientation.signs 4 0x7263936286326032))).map Grid.toRows)
private def box12112_17_gram372_run0 : Option (Grid 12) := box12112_17_gram372_run0Rows.map Grid.ofRows
private theorem box12112_17_gram372_run0_eq : (box12112_17_gram371_left.bind (run row12112Orientation.signs 4 0x7263936286326032)) = box12112_17_gram372_run0 := by decide +kernel

private theorem box12112_17_gram372_run : box12112_17_gram371_left.bind (run row12112Orientation.signs 4 0x7263936286326032) = box12112_17_gram372_run0 :=
  box12112_17_gram372_run0_eq

private def box12112_17_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram372_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram372_left : Option (Grid 12) := box12112_17_gram372_leftRows.map Grid.ofRows
private theorem box12112_17_gram372_left_eq : splitChild? row12112Orientation.signs box12112_17_gram372_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram372_left := by decide +kernel

private def box12112_17_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram372_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram372_right : Option (Grid 12) := box12112_17_gram372_rightRows.map Grid.ofRows
private theorem box12112_17_gram372_right_eq : splitChild? row12112Orientation.signs box12112_17_gram372_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram372_right := by decide +kernel

private def box12112_17_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram372_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132))).map Grid.toRows)
private def box12112_17_gram373_run0 : Option (Grid 12) := box12112_17_gram373_run0Rows.map Grid.ofRows
private theorem box12112_17_gram373_run0_eq : (box12112_17_gram372_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132)) = box12112_17_gram373_run0 := by decide +kernel

private theorem box12112_17_gram373_run : box12112_17_gram372_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132) = box12112_17_gram373_run0 :=
  box12112_17_gram373_run0_eq

def box12112_17_gram373 : Tree 12 := .close 8 0x82968632829692717283918386328132
private theorem box12112_17_gram373_checked : box12112_17_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram373_run (by decide +kernel)

private def box12112_17_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram372_right.bind (run row12112Orientation.signs 32 0x8421849042969286908664838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032))).map Grid.toRows)
private def box12112_17_gram374_run0 : Option (Grid 12) := box12112_17_gram374_run0Rows.map Grid.ofRows
private theorem box12112_17_gram374_run0_eq : (box12112_17_gram372_right.bind (run row12112Orientation.signs 32 0x8421849042969286908664838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032)) = box12112_17_gram374_run0 := by decide +kernel

private def box12112_17_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram374_run0.bind (run row12112Orientation.signs 5 0x84218490429692869086))).map Grid.toRows)
private def box12112_17_gram374_run32 : Option (Grid 12) := box12112_17_gram374_run32Rows.map Grid.ofRows
private theorem box12112_17_gram374_run32_eq : (box12112_17_gram374_run0.bind (run row12112Orientation.signs 5 0x84218490429692869086)) = box12112_17_gram374_run32 := by decide +kernel

private theorem box12112_17_gram374_run : box12112_17_gram372_right.bind (run row12112Orientation.signs 37 0x8421849042969286908664838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032) = box12112_17_gram374_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8421849042969286908664838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032 box12112_17_gram374_run0_eq (box12112_17_gram374_run32_eq)

def box12112_17_gram374 : Tree 12 := .close 37 0x8421849042969286908664838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032
private theorem box12112_17_gram374_checked : box12112_17_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram374_run (by decide +kernel)

def box12112_17_gram372 : Tree 12 := .split 4 0x7263936286326032 2 8 (-103422215487223) box12112_17_gram373 box12112_17_gram374
private theorem box12112_17_gram372_checked : box12112_17_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram371_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram372_run box12112_17_gram372_left_eq box12112_17_gram372_right_eq box12112_17_gram373_checked box12112_17_gram374_checked

private def box12112_17_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram371_right.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_17_gram375_run0 : Option (Grid 12) := box12112_17_gram375_run0Rows.map Grid.ofRows
private theorem box12112_17_gram375_run0_eq : (box12112_17_gram371_right.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_17_gram375_run0 := by decide +kernel

private theorem box12112_17_gram375_run : box12112_17_gram371_right.bind (run row12112Orientation.signs 2 0x72639362) = box12112_17_gram375_run0 :=
  box12112_17_gram375_run0_eq

private def box12112_17_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram375_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram375_left : Option (Grid 12) := box12112_17_gram375_leftRows.map Grid.ofRows
private theorem box12112_17_gram375_left_eq : splitChild? row12112Orientation.signs box12112_17_gram375_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram375_left := by decide +kernel

private def box12112_17_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram375_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram375_right : Option (Grid 12) := box12112_17_gram375_rightRows.map Grid.ofRows
private theorem box12112_17_gram375_right_eq : splitChild? row12112Orientation.signs box12112_17_gram375_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram375_right := by decide +kernel

private def box12112_17_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram375_left.bind (run row12112Orientation.signs 5 0x76837283918386328132))).map Grid.toRows)
private def box12112_17_gram376_run0 : Option (Grid 12) := box12112_17_gram376_run0Rows.map Grid.ofRows
private theorem box12112_17_gram376_run0_eq : (box12112_17_gram375_left.bind (run row12112Orientation.signs 5 0x76837283918386328132)) = box12112_17_gram376_run0 := by decide +kernel

private theorem box12112_17_gram376_run : box12112_17_gram375_left.bind (run row12112Orientation.signs 5 0x76837283918386328132) = box12112_17_gram376_run0 :=
  box12112_17_gram376_run0_eq

private def box12112_17_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram376_run0 0 0 2 3 (79424201392298) false).map Grid.toRows)
private def box12112_17_gram376_left : Option (Grid 12) := box12112_17_gram376_leftRows.map Grid.ofRows
private theorem box12112_17_gram376_left_eq : splitChild? row12112Orientation.signs box12112_17_gram376_run0 0 0 2 3 (79424201392298) false = box12112_17_gram376_left := by decide +kernel

private def box12112_17_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram376_run0 0 0 2 3 (79424201392298) true).map Grid.toRows)
private def box12112_17_gram376_right : Option (Grid 12) := box12112_17_gram376_rightRows.map Grid.ofRows
private theorem box12112_17_gram376_right_eq : splitChild? row12112Orientation.signs box12112_17_gram376_run0 0 0 2 3 (79424201392298) true = box12112_17_gram376_right := by decide +kernel

private def box12112_17_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram376_left.bind (run row12112Orientation.signs 21 0x805484615461869061988063518286326532813290717063538290628652815265326132513260322130))).map Grid.toRows)
private def box12112_17_gram377_run0 : Option (Grid 12) := box12112_17_gram377_run0Rows.map Grid.ofRows
private theorem box12112_17_gram377_run0_eq : (box12112_17_gram376_left.bind (run row12112Orientation.signs 21 0x805484615461869061988063518286326532813290717063538290628652815265326132513260322130)) = box12112_17_gram377_run0 := by decide +kernel

private theorem box12112_17_gram377_run : box12112_17_gram376_left.bind (run row12112Orientation.signs 21 0x805484615461869061988063518286326532813290717063538290628652815265326132513260322130) = box12112_17_gram377_run0 :=
  box12112_17_gram377_run0_eq

def box12112_17_gram377 : Tree 12 := .close 21 0x805484615461869061988063518286326532813290717063538290628652815265326132513260322130
private theorem box12112_17_gram377_checked : box12112_17_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram376_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram377_run (by decide +kernel)

private def box12112_17_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram376_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_17_gram378_run0 : Option (Grid 12) := box12112_17_gram378_run0Rows.map Grid.ofRows
private theorem box12112_17_gram378_run0_eq : (box12112_17_gram376_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_17_gram378_run0 := by decide +kernel

private theorem box12112_17_gram378_run : box12112_17_gram376_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_17_gram378_run0 :=
  box12112_17_gram378_run0_eq

def box12112_17_gram378 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_17_gram378_checked : box12112_17_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram376_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram378_run (by decide +kernel)

def box12112_17_gram376 : Tree 12 := .split 5 0x76837283918386328132 2 3 (79424201392298) box12112_17_gram377 box12112_17_gram378
private theorem box12112_17_gram376_checked : box12112_17_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram376_run box12112_17_gram376_left_eq box12112_17_gram376_right_eq box12112_17_gram377_checked box12112_17_gram378_checked

private def box12112_17_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram375_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b276b16576838632763265325132728353828652))).map Grid.toRows)
private def box12112_17_gram379_run0 : Option (Grid 12) := box12112_17_gram379_run0Rows.map Grid.ofRows
private theorem box12112_17_gram379_run0_eq : (box12112_17_gram375_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b276b16576838632763265325132728353828652)) = box12112_17_gram379_run0 := by decide +kernel

private theorem box12112_17_gram379_run : box12112_17_gram375_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b276b16576838632763265325132728353828652) = box12112_17_gram379_run0 :=
  box12112_17_gram379_run0_eq

private def box12112_17_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram379_run0 0 0 2 3 (79424201392298) false).map Grid.toRows)
private def box12112_17_gram379_left : Option (Grid 12) := box12112_17_gram379_leftRows.map Grid.ofRows
private theorem box12112_17_gram379_left_eq : splitChild? row12112Orientation.signs box12112_17_gram379_run0 0 0 2 3 (79424201392298) false = box12112_17_gram379_left := by decide +kernel

private def box12112_17_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram379_run0 0 0 2 3 (79424201392298) true).map Grid.toRows)
private def box12112_17_gram379_right : Option (Grid 12) := box12112_17_gram379_rightRows.map Grid.ofRows
private theorem box12112_17_gram379_right_eq : splitChild? row12112Orientation.signs box12112_17_gram379_run0 0 0 2 3 (79424201392298) true = box12112_17_gram379_right := by decide +kernel

private def box12112_17_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram379_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130))).map Grid.toRows)
private def box12112_17_gram380_run0 : Option (Grid 12) := box12112_17_gram380_run0Rows.map Grid.ofRows
private theorem box12112_17_gram380_run0_eq : (box12112_17_gram379_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130)) = box12112_17_gram380_run0 := by decide +kernel

private theorem box12112_17_gram380_run : box12112_17_gram379_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130) = box12112_17_gram380_run0 :=
  box12112_17_gram380_run0_eq

def box12112_17_gram380 : Tree 12 := .close 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130
private theorem box12112_17_gram380_checked : box12112_17_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram380_run (by decide +kernel)

private def box12112_17_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram379_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130))).map Grid.toRows)
private def box12112_17_gram381_run0 : Option (Grid 12) := box12112_17_gram381_run0Rows.map Grid.ofRows
private theorem box12112_17_gram381_run0_eq : (box12112_17_gram379_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130)) = box12112_17_gram381_run0 := by decide +kernel

private theorem box12112_17_gram381_run : box12112_17_gram379_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130) = box12112_17_gram381_run0 :=
  box12112_17_gram381_run0_eq

def box12112_17_gram381 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130
private theorem box12112_17_gram381_checked : box12112_17_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram381_run (by decide +kernel)

def box12112_17_gram379 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b276b16576838632763265325132728353828652 2 3 (79424201392298) box12112_17_gram380 box12112_17_gram381
private theorem box12112_17_gram379_checked : box12112_17_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram379_run box12112_17_gram379_left_eq box12112_17_gram379_right_eq box12112_17_gram380_checked box12112_17_gram381_checked

def box12112_17_gram375 : Tree 12 := .split 2 0x72639362 2 8 (-103422215487223) box12112_17_gram376 box12112_17_gram379
private theorem box12112_17_gram375_checked : box12112_17_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram375_run box12112_17_gram375_left_eq box12112_17_gram375_right_eq box12112_17_gram376_checked box12112_17_gram379_checked

def box12112_17_gram371 : Tree 12 := .split 3 0x927172832130 3 6 (-19427885268775) box12112_17_gram372 box12112_17_gram375
private theorem box12112_17_gram371_checked : box12112_17_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram371_run box12112_17_gram371_left_eq box12112_17_gram371_right_eq box12112_17_gram372_checked box12112_17_gram375_checked

def box12112_17_gram363 : Tree 12 := .split 0 0x0 2 3 (71331312363068) box12112_17_gram364 box12112_17_gram371
private theorem box12112_17_gram363_checked : box12112_17_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram363_run box12112_17_gram363_left_eq box12112_17_gram363_right_eq box12112_17_gram364_checked box12112_17_gram371_checked

private def box12112_17_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram362_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_17_gram382_run0 : Option (Grid 12) := box12112_17_gram382_run0Rows.map Grid.ofRows
private theorem box12112_17_gram382_run0_eq : (box12112_17_gram362_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_17_gram382_run0 := by decide +kernel

private theorem box12112_17_gram382_run : box12112_17_gram362_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_17_gram382_run0 :=
  box12112_17_gram382_run0_eq

private def box12112_17_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram382_run0 0 0 2 3 (71331312363068) false).map Grid.toRows)
private def box12112_17_gram382_left : Option (Grid 12) := box12112_17_gram382_leftRows.map Grid.ofRows
private theorem box12112_17_gram382_left_eq : splitChild? row12112Orientation.signs box12112_17_gram382_run0 0 0 2 3 (71331312363068) false = box12112_17_gram382_left := by decide +kernel

private def box12112_17_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram382_run0 0 0 2 3 (71331312363068) true).map Grid.toRows)
private def box12112_17_gram382_right : Option (Grid 12) := box12112_17_gram382_rightRows.map Grid.ofRows
private theorem box12112_17_gram382_right_eq : splitChild? row12112Orientation.signs box12112_17_gram382_run0 0 0 2 3 (71331312363068) true = box12112_17_gram382_right := by decide +kernel

private def box12112_17_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram382_left.bind (run row12112Orientation.signs 18 0x432142104398428584616194648040319182936243819286806386328132613260322130))).map Grid.toRows)
private def box12112_17_gram383_run0 : Option (Grid 12) := box12112_17_gram383_run0Rows.map Grid.ofRows
private theorem box12112_17_gram383_run0_eq : (box12112_17_gram382_left.bind (run row12112Orientation.signs 18 0x432142104398428584616194648040319182936243819286806386328132613260322130)) = box12112_17_gram383_run0 := by decide +kernel

private theorem box12112_17_gram383_run : box12112_17_gram382_left.bind (run row12112Orientation.signs 18 0x432142104398428584616194648040319182936243819286806386328132613260322130) = box12112_17_gram383_run0 :=
  box12112_17_gram383_run0_eq

def box12112_17_gram383 : Tree 12 := .close 18 0x432142104398428584616194648040319182936243819286806386328132613260322130
private theorem box12112_17_gram383_checked : box12112_17_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram382_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram383_run (by decide +kernel)

private def box12112_17_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram382_right.bind (run row12112Orientation.signs 7 0x76324210b1657283613251322130))).map Grid.toRows)
private def box12112_17_gram384_run0 : Option (Grid 12) := box12112_17_gram384_run0Rows.map Grid.ofRows
private theorem box12112_17_gram384_run0_eq : (box12112_17_gram382_right.bind (run row12112Orientation.signs 7 0x76324210b1657283613251322130)) = box12112_17_gram384_run0 := by decide +kernel

private theorem box12112_17_gram384_run : box12112_17_gram382_right.bind (run row12112Orientation.signs 7 0x76324210b1657283613251322130) = box12112_17_gram384_run0 :=
  box12112_17_gram384_run0_eq

private def box12112_17_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram384_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram384_left : Option (Grid 12) := box12112_17_gram384_leftRows.map Grid.ofRows
private theorem box12112_17_gram384_left_eq : splitChild? row12112Orientation.signs box12112_17_gram384_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram384_left := by decide +kernel

private def box12112_17_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram384_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram384_right : Option (Grid 12) := box12112_17_gram384_rightRows.map Grid.ofRows
private theorem box12112_17_gram384_right_eq : splitChild? row12112Orientation.signs box12112_17_gram384_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram384_right := by decide +kernel

private def box12112_17_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram384_left.bind (run row12112Orientation.signs 3 0xb27676836032))).map Grid.toRows)
private def box12112_17_gram385_run0 : Option (Grid 12) := box12112_17_gram385_run0Rows.map Grid.ofRows
private theorem box12112_17_gram385_run0_eq : (box12112_17_gram384_left.bind (run row12112Orientation.signs 3 0xb27676836032)) = box12112_17_gram385_run0 := by decide +kernel

private theorem box12112_17_gram385_run : box12112_17_gram384_left.bind (run row12112Orientation.signs 3 0xb27676836032) = box12112_17_gram385_run0 :=
  box12112_17_gram385_run0_eq

private def box12112_17_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram385_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram385_left : Option (Grid 12) := box12112_17_gram385_leftRows.map Grid.ofRows
private theorem box12112_17_gram385_left_eq : splitChild? row12112Orientation.signs box12112_17_gram385_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram385_left := by decide +kernel

private def box12112_17_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram385_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram385_right : Option (Grid 12) := box12112_17_gram385_rightRows.map Grid.ofRows
private theorem box12112_17_gram385_right_eq : splitChild? row12112Orientation.signs box12112_17_gram385_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram385_right := by decide +kernel

private def box12112_17_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram385_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632))).map Grid.toRows)
private def box12112_17_gram386_run0 : Option (Grid 12) := box12112_17_gram386_run0Rows.map Grid.ofRows
private theorem box12112_17_gram386_run0_eq : (box12112_17_gram385_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632)) = box12112_17_gram386_run0 := by decide +kernel

private theorem box12112_17_gram386_run : box12112_17_gram385_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632) = box12112_17_gram386_run0 :=
  box12112_17_gram386_run0_eq

private def box12112_17_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram386_run0 0 0 2 3 (79424201392298) false).map Grid.toRows)
private def box12112_17_gram386_left : Option (Grid 12) := box12112_17_gram386_leftRows.map Grid.ofRows
private theorem box12112_17_gram386_left_eq : splitChild? row12112Orientation.signs box12112_17_gram386_run0 0 0 2 3 (79424201392298) false = box12112_17_gram386_left := by decide +kernel

private def box12112_17_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram386_run0 0 0 2 3 (79424201392298) true).map Grid.toRows)
private def box12112_17_gram386_right : Option (Grid 12) := box12112_17_gram386_rightRows.map Grid.ofRows
private theorem box12112_17_gram386_right_eq : splitChild? row12112Orientation.signs box12112_17_gram386_run0 0 0 2 3 (79424201392298) true = box12112_17_gram386_right := by decide +kernel

private def box12112_17_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram386_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130))).map Grid.toRows)
private def box12112_17_gram387_run0 : Option (Grid 12) := box12112_17_gram387_run0Rows.map Grid.ofRows
private theorem box12112_17_gram387_run0_eq : (box12112_17_gram386_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130)) = box12112_17_gram387_run0 := by decide +kernel

private theorem box12112_17_gram387_run : box12112_17_gram386_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130) = box12112_17_gram387_run0 :=
  box12112_17_gram387_run0_eq

def box12112_17_gram387 : Tree 12 := .close 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130
private theorem box12112_17_gram387_checked : box12112_17_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram387_run (by decide +kernel)

private def box12112_17_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram386_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56391825182653281322130))).map Grid.toRows)
private def box12112_17_gram388_run0 : Option (Grid 12) := box12112_17_gram388_run0Rows.map Grid.ofRows
private theorem box12112_17_gram388_run0_eq : (box12112_17_gram386_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56391825182653281322130)) = box12112_17_gram388_run0 := by decide +kernel

private theorem box12112_17_gram388_run : box12112_17_gram386_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56391825182653281322130) = box12112_17_gram388_run0 :=
  box12112_17_gram388_run0_eq

def box12112_17_gram388 : Tree 12 := .close 11 0x21b7b1a5a19472837183b56391825182653281322130
private theorem box12112_17_gram388_checked : box12112_17_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram388_run (by decide +kernel)

def box12112_17_gram386 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632 2 3 (79424201392298) box12112_17_gram387 box12112_17_gram388
private theorem box12112_17_gram386_checked : box12112_17_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram386_run box12112_17_gram386_left_eq box12112_17_gram386_right_eq box12112_17_gram387_checked box12112_17_gram388_checked

private def box12112_17_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram385_right.bind (run row12112Orientation.signs 9 0x619491848421648042858063918286328132))).map Grid.toRows)
private def box12112_17_gram389_run0 : Option (Grid 12) := box12112_17_gram389_run0Rows.map Grid.ofRows
private theorem box12112_17_gram389_run0_eq : (box12112_17_gram385_right.bind (run row12112Orientation.signs 9 0x619491848421648042858063918286328132)) = box12112_17_gram389_run0 := by decide +kernel

private theorem box12112_17_gram389_run : box12112_17_gram385_right.bind (run row12112Orientation.signs 9 0x619491848421648042858063918286328132) = box12112_17_gram389_run0 :=
  box12112_17_gram389_run0_eq

def box12112_17_gram389 : Tree 12 := .close 9 0x619491848421648042858063918286328132
private theorem box12112_17_gram389_checked : box12112_17_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram389_run (by decide +kernel)

def box12112_17_gram385 : Tree 12 := .split 3 0xb27676836032 2 8 (-80379861973071) box12112_17_gram386 box12112_17_gram389
private theorem box12112_17_gram385_checked : box12112_17_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram385_run box12112_17_gram385_left_eq box12112_17_gram385_right_eq box12112_17_gram386_checked box12112_17_gram389_checked

private def box12112_17_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram384_right.bind (run row12112Orientation.signs 32 0xb38792868673b86376b3b873b387b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2767683b2638632))).map Grid.toRows)
private def box12112_17_gram390_run0 : Option (Grid 12) := box12112_17_gram390_run0Rows.map Grid.ofRows
private theorem box12112_17_gram390_run0_eq : (box12112_17_gram384_right.bind (run row12112Orientation.signs 32 0xb38792868673b86376b3b873b387b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2767683b2638632)) = box12112_17_gram390_run0 := by decide +kernel

private def box12112_17_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram390_run0.bind (run row12112Orientation.signs 3 0xb38792868673))).map Grid.toRows)
private def box12112_17_gram390_run32 : Option (Grid 12) := box12112_17_gram390_run32Rows.map Grid.ofRows
private theorem box12112_17_gram390_run32_eq : (box12112_17_gram390_run0.bind (run row12112Orientation.signs 3 0xb38792868673)) = box12112_17_gram390_run32 := by decide +kernel

private theorem box12112_17_gram390_run : box12112_17_gram384_right.bind (run row12112Orientation.signs 35 0xb38792868673b86376b3b873b387b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2767683b2638632) = box12112_17_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb38792868673b86376b3b873b387b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2767683b2638632 box12112_17_gram390_run0_eq (box12112_17_gram390_run32_eq)

private def box12112_17_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram390_run32 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram390_left : Option (Grid 12) := box12112_17_gram390_leftRows.map Grid.ofRows
private theorem box12112_17_gram390_left_eq : splitChild? row12112Orientation.signs box12112_17_gram390_run32 0 0 2 8 (-80379861973071) false = box12112_17_gram390_left := by decide +kernel

private def box12112_17_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram390_run32 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram390_right : Option (Grid 12) := box12112_17_gram390_rightRows.map Grid.ofRows
private theorem box12112_17_gram390_right_eq : splitChild? row12112Orientation.signs box12112_17_gram390_run32 0 0 2 8 (-80379861973071) true = box12112_17_gram390_right := by decide +kernel

private def box12112_17_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram390_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563726365825382918251828132))).map Grid.toRows)
private def box12112_17_gram391_run0 : Option (Grid 12) := box12112_17_gram391_run0Rows.map Grid.ofRows
private theorem box12112_17_gram391_run0_eq : (box12112_17_gram390_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563726365825382918251828132)) = box12112_17_gram391_run0 := by decide +kernel

private theorem box12112_17_gram391_run : box12112_17_gram390_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563726365825382918251828132) = box12112_17_gram391_run0 :=
  box12112_17_gram391_run0_eq

def box12112_17_gram391 : Tree 12 := .close 11 0x21b7b1a5a1947183b563726365825382918251828132
private theorem box12112_17_gram391_checked : box12112_17_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram391_run (by decide +kernel)

private def box12112_17_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram390_right.bind (run row12112Orientation.signs 15 0xb231b321b387b1a5a194b863b563b26365825382b1829182518286328132))).map Grid.toRows)
private def box12112_17_gram392_run0 : Option (Grid 12) := box12112_17_gram392_run0Rows.map Grid.ofRows
private theorem box12112_17_gram392_run0_eq : (box12112_17_gram390_right.bind (run row12112Orientation.signs 15 0xb231b321b387b1a5a194b863b563b26365825382b1829182518286328132)) = box12112_17_gram392_run0 := by decide +kernel

private theorem box12112_17_gram392_run : box12112_17_gram390_right.bind (run row12112Orientation.signs 15 0xb231b321b387b1a5a194b863b563b26365825382b1829182518286328132) = box12112_17_gram392_run0 :=
  box12112_17_gram392_run0_eq

def box12112_17_gram392 : Tree 12 := .close 15 0xb231b321b387b1a5a194b863b563b26365825382b1829182518286328132
private theorem box12112_17_gram392_checked : box12112_17_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram392_run (by decide +kernel)

def box12112_17_gram390 : Tree 12 := .split 35 0xb38792868673b86376b3b873b387b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2767683b2638632 2 8 (-80379861973071) box12112_17_gram391 box12112_17_gram392
private theorem box12112_17_gram390_checked : box12112_17_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram390_run box12112_17_gram390_left_eq box12112_17_gram390_right_eq box12112_17_gram391_checked box12112_17_gram392_checked

def box12112_17_gram384 : Tree 12 := .split 7 0x76324210b1657283613251322130 3 6 (-19427885268775) box12112_17_gram385 box12112_17_gram390
private theorem box12112_17_gram384_checked : box12112_17_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram384_run box12112_17_gram384_left_eq box12112_17_gram384_right_eq box12112_17_gram385_checked box12112_17_gram390_checked

def box12112_17_gram382 : Tree 12 := .split 1 0x8652 2 3 (71331312363068) box12112_17_gram383 box12112_17_gram384
private theorem box12112_17_gram382_checked : box12112_17_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram382_run box12112_17_gram382_left_eq box12112_17_gram382_right_eq box12112_17_gram383_checked box12112_17_gram384_checked

def box12112_17_gram362 : Tree 12 := .split 4 0x5120726350636532 2 8 (-91901038730147) box12112_17_gram363 box12112_17_gram382
theorem box12112_17_gram362_checked : box12112_17_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram362_run box12112_17_gram362_left_eq box12112_17_gram362_right_eq box12112_17_gram363_checked box12112_17_gram382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
