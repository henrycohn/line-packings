module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram382_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_24_gram383_run0 : Option (Grid 12) := box12112_24_gram383_run0Rows.map Grid.ofRows
private theorem box12112_24_gram383_run0_eq : (box12112_24_gram382_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_24_gram383_run0 := by decide +kernel

private theorem box12112_24_gram383_run : box12112_24_gram382_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_24_gram383_run0 :=
  box12112_24_gram383_run0_eq

private def box12112_24_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram383_run0 0 0 3 6 (-51665818543026) false).map Grid.toRows)
private def box12112_24_gram383_left : Option (Grid 12) := box12112_24_gram383_leftRows.map Grid.ofRows
private theorem box12112_24_gram383_left_eq : splitChild? row12112Orientation.signs box12112_24_gram383_run0 0 0 3 6 (-51665818543026) false = box12112_24_gram383_left := by decide +kernel

private def box12112_24_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram383_run0 0 0 3 6 (-51665818543026) true).map Grid.toRows)
private def box12112_24_gram383_right : Option (Grid 12) := box12112_24_gram383_rightRows.map Grid.ofRows
private theorem box12112_24_gram383_right_eq : splitChild? row12112Orientation.signs box12112_24_gram383_run0 0 0 3 6 (-51665818543026) true = box12112_24_gram383_right := by decide +kernel

private def box12112_24_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram383_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_24_gram384_run0 : Option (Grid 12) := box12112_24_gram384_run0Rows.map Grid.ofRows
private theorem box12112_24_gram384_run0_eq : (box12112_24_gram383_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_24_gram384_run0 := by decide +kernel

private theorem box12112_24_gram384_run : box12112_24_gram383_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_24_gram384_run0 :=
  box12112_24_gram384_run0_eq

private def box12112_24_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram384_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram384_left : Option (Grid 12) := box12112_24_gram384_leftRows.map Grid.ofRows
private theorem box12112_24_gram384_left_eq : splitChild? row12112Orientation.signs box12112_24_gram384_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram384_left := by decide +kernel

private def box12112_24_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram384_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram384_right : Option (Grid 12) := box12112_24_gram384_rightRows.map Grid.ofRows
private theorem box12112_24_gram384_right_eq : splitChild? row12112Orientation.signs box12112_24_gram384_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram384_right := by decide +kernel

private theorem box12112_24_gram385_run : box12112_24_gram384_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram384_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram384_left

private def box12112_24_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram384_left 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram385_left : Option (Grid 12) := box12112_24_gram385_leftRows.map Grid.ofRows
private theorem box12112_24_gram385_left_eq : splitChild? row12112Orientation.signs box12112_24_gram384_left 0 0 2 3 (42535658908572) false = box12112_24_gram385_left := by decide +kernel

private def box12112_24_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram384_left 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram385_right : Option (Grid 12) := box12112_24_gram385_rightRows.map Grid.ofRows
private theorem box12112_24_gram385_right_eq : splitChild? row12112Orientation.signs box12112_24_gram384_left 0 0 2 3 (42535658908572) true = box12112_24_gram385_right := by decide +kernel

private def box12112_24_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram385_left.bind (run row12112Orientation.signs 9 0x403143818132728381635382863261322130))).map Grid.toRows)
private def box12112_24_gram386_run0 : Option (Grid 12) := box12112_24_gram386_run0Rows.map Grid.ofRows
private theorem box12112_24_gram386_run0_eq : (box12112_24_gram385_left.bind (run row12112Orientation.signs 9 0x403143818132728381635382863261322130)) = box12112_24_gram386_run0 := by decide +kernel

private theorem box12112_24_gram386_run : box12112_24_gram385_left.bind (run row12112Orientation.signs 9 0x403143818132728381635382863261322130) = box12112_24_gram386_run0 :=
  box12112_24_gram386_run0_eq

private def box12112_24_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram386_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram386_left : Option (Grid 12) := box12112_24_gram386_leftRows.map Grid.ofRows
private theorem box12112_24_gram386_left_eq : splitChild? row12112Orientation.signs box12112_24_gram386_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram386_left := by decide +kernel

private def box12112_24_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram386_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram386_right : Option (Grid 12) := box12112_24_gram386_rightRows.map Grid.ofRows
private theorem box12112_24_gram386_right_eq : splitChild? row12112Orientation.signs box12112_24_gram386_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram386_right := by decide +kernel

private def box12112_24_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram386_left.bind (run row12112Orientation.signs 16 0x6480843143104031431040314310936240314310928665326132603240314310))).map Grid.toRows)
private def box12112_24_gram387_run0 : Option (Grid 12) := box12112_24_gram387_run0Rows.map Grid.ofRows
private theorem box12112_24_gram387_run0_eq : (box12112_24_gram386_left.bind (run row12112Orientation.signs 16 0x6480843143104031431040314310936240314310928665326132603240314310)) = box12112_24_gram387_run0 := by decide +kernel

private theorem box12112_24_gram387_run : box12112_24_gram386_left.bind (run row12112Orientation.signs 16 0x6480843143104031431040314310936240314310928665326132603240314310) = box12112_24_gram387_run0 :=
  box12112_24_gram387_run0_eq

private def box12112_24_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram387_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram387_left : Option (Grid 12) := box12112_24_gram387_leftRows.map Grid.ofRows
private theorem box12112_24_gram387_left_eq : splitChild? row12112Orientation.signs box12112_24_gram387_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram387_left := by decide +kernel

private def box12112_24_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram387_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram387_right : Option (Grid 12) := box12112_24_gram387_rightRows.map Grid.ofRows
private theorem box12112_24_gram387_right_eq : splitChild? row12112Orientation.signs box12112_24_gram387_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram387_right := by decide +kernel

private def box12112_24_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram387_left.bind (run row12112Orientation.signs 8 0x82969276928576837283956365828632))).map Grid.toRows)
private def box12112_24_gram388_run0 : Option (Grid 12) := box12112_24_gram388_run0Rows.map Grid.ofRows
private theorem box12112_24_gram388_run0_eq : (box12112_24_gram387_left.bind (run row12112Orientation.signs 8 0x82969276928576837283956365828632)) = box12112_24_gram388_run0 := by decide +kernel

private theorem box12112_24_gram388_run : box12112_24_gram387_left.bind (run row12112Orientation.signs 8 0x82969276928576837283956365828632) = box12112_24_gram388_run0 :=
  box12112_24_gram388_run0_eq

def box12112_24_gram388 : Tree 12 := .close 8 0x82969276928576837283956365828632
private theorem box12112_24_gram388_checked : box12112_24_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram388_run (by decide +kernel)

private def box12112_24_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram387_right.bind (run row12112Orientation.signs 14 0x61848463864343826481428184314231432142969286928386328132))).map Grid.toRows)
private def box12112_24_gram389_run0 : Option (Grid 12) := box12112_24_gram389_run0Rows.map Grid.ofRows
private theorem box12112_24_gram389_run0_eq : (box12112_24_gram387_right.bind (run row12112Orientation.signs 14 0x61848463864343826481428184314231432142969286928386328132)) = box12112_24_gram389_run0 := by decide +kernel

private theorem box12112_24_gram389_run : box12112_24_gram387_right.bind (run row12112Orientation.signs 14 0x61848463864343826481428184314231432142969286928386328132) = box12112_24_gram389_run0 :=
  box12112_24_gram389_run0_eq

def box12112_24_gram389 : Tree 12 := .close 14 0x61848463864343826481428184314231432142969286928386328132
private theorem box12112_24_gram389_checked : box12112_24_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram389_run (by decide +kernel)

def box12112_24_gram387 : Tree 12 := .split 16 0x6480843143104031431040314310936240314310928665326132603240314310 2 8 (-106133392324147) box12112_24_gram388 box12112_24_gram389
private theorem box12112_24_gram387_checked : box12112_24_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram387_run box12112_24_gram387_left_eq box12112_24_gram387_right_eq box12112_24_gram388_checked box12112_24_gram389_checked

private def box12112_24_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram386_right.bind (run row12112Orientation.signs 32 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387b873b863b263b387b873b863b372b263b372423140314296b2639263b372648043109283b263b37293628431403143109286b276768386326532613240314310))).map Grid.toRows)
private def box12112_24_gram390_run0 : Option (Grid 12) := box12112_24_gram390_run0Rows.map Grid.ofRows
private theorem box12112_24_gram390_run0_eq : (box12112_24_gram386_right.bind (run row12112Orientation.signs 32 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387b873b863b263b387b873b863b372b263b372423140314296b2639263b372648043109283b263b37293628431403143109286b276768386326532613240314310)) = box12112_24_gram390_run0 := by decide +kernel

private def box12112_24_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram390_run0.bind (run row12112Orientation.signs 32 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387))).map Grid.toRows)
private def box12112_24_gram390_run32 : Option (Grid 12) := box12112_24_gram390_run32Rows.map Grid.ofRows
private theorem box12112_24_gram390_run32_eq : (box12112_24_gram390_run0.bind (run row12112Orientation.signs 32 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387)) = box12112_24_gram390_run32 := by decide +kernel

private def box12112_24_gram390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram390_run32.bind (run row12112Orientation.signs 5 0x54bab387429676b3b873))).map Grid.toRows)
private def box12112_24_gram390_run64 : Option (Grid 12) := box12112_24_gram390_run64Rows.map Grid.ofRows
private theorem box12112_24_gram390_run64_eq : (box12112_24_gram390_run32.bind (run row12112Orientation.signs 5 0x54bab387429676b3b873)) = box12112_24_gram390_run64 := by decide +kernel

private theorem box12112_24_gram390_run : box12112_24_gram386_right.bind (run row12112Orientation.signs 69 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387b873b863b263b387b873b863b372b263b372423140314296b2639263b372648043109283b263b37293628431403143109286b276768386326532613240314310) = box12112_24_gram390_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387b873b863b263b387b873b863b372b263b372423140314296b2639263b372648043109283b263b37293628431403143109286b276768386326532613240314310 box12112_24_gram390_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387 box12112_24_gram390_run32_eq (box12112_24_gram390_run64_eq))

private def box12112_24_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram390_run64 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram390_left : Option (Grid 12) := box12112_24_gram390_leftRows.map Grid.ofRows
private theorem box12112_24_gram390_left_eq : splitChild? row12112Orientation.signs box12112_24_gram390_run64 0 0 2 8 (-106133392324147) false = box12112_24_gram390_left := by decide +kernel

private def box12112_24_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram390_run64 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram390_right : Option (Grid 12) := box12112_24_gram390_rightRows.map Grid.ofRows
private theorem box12112_24_gram390_right_eq : splitChild? row12112Orientation.signs box12112_24_gram390_run64 0 0 2 8 (-106133392324147) true = box12112_24_gram390_right := by decide +kernel

private def box12112_24_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram390_left.bind (run row12112Orientation.signs 25 0x8164648384636453864343b28692653242818431432154bab38742969286927676b37283b873b563b4536453658253828632))).map Grid.toRows)
private def box12112_24_gram391_run0 : Option (Grid 12) := box12112_24_gram391_run0Rows.map Grid.ofRows
private theorem box12112_24_gram391_run0_eq : (box12112_24_gram390_left.bind (run row12112Orientation.signs 25 0x8164648384636453864343b28692653242818431432154bab38742969286927676b37283b873b563b4536453658253828632)) = box12112_24_gram391_run0 := by decide +kernel

private theorem box12112_24_gram391_run : box12112_24_gram390_left.bind (run row12112Orientation.signs 25 0x8164648384636453864343b28692653242818431432154bab38742969286927676b37283b873b563b4536453658253828632) = box12112_24_gram391_run0 :=
  box12112_24_gram391_run0_eq

def box12112_24_gram391 : Tree 12 := .close 25 0x8164648384636453864343b28692653242818431432154bab38742969286927676b37283b873b563b4536453658253828632
private theorem box12112_24_gram391_checked : box12112_24_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram391_run (by decide +kernel)

private def box12112_24_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram390_right.bind (run row12112Orientation.signs 20 0x8164648384636453864343b2428184314321b387b8738673b2634263645365825382b83286328132))).map Grid.toRows)
private def box12112_24_gram392_run0 : Option (Grid 12) := box12112_24_gram392_run0Rows.map Grid.ofRows
private theorem box12112_24_gram392_run0_eq : (box12112_24_gram390_right.bind (run row12112Orientation.signs 20 0x8164648384636453864343b2428184314321b387b8738673b2634263645365825382b83286328132)) = box12112_24_gram392_run0 := by decide +kernel

private theorem box12112_24_gram392_run : box12112_24_gram390_right.bind (run row12112Orientation.signs 20 0x8164648384636453864343b2428184314321b387b8738673b2634263645365825382b83286328132) = box12112_24_gram392_run0 :=
  box12112_24_gram392_run0_eq

def box12112_24_gram392 : Tree 12 := .close 20 0x8164648384636453864343b2428184314321b387b8738673b2634263645365825382b83286328132
private theorem box12112_24_gram392_checked : box12112_24_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram392_run (by decide +kernel)

def box12112_24_gram390 : Tree 12 := .split 69 0x54bab387429676b3b8736453b832b532b43254bab387b873b263b832b532b432b387b873b263b832b387b873b263b832b3874296b873b263b8326480b387b873b263b83284314310b387b873b863b263b387b873b863b372b263b372423140314296b2639263b372648043109283b263b37293628431403143109286b276768386326532613240314310 2 8 (-106133392324147) box12112_24_gram391 box12112_24_gram392
private theorem box12112_24_gram390_checked : box12112_24_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram390_run box12112_24_gram390_left_eq box12112_24_gram390_right_eq box12112_24_gram391_checked box12112_24_gram392_checked

def box12112_24_gram386 : Tree 12 := .split 9 0x403143818132728381635382863261322130 3 6 (-63487257202944) box12112_24_gram387 box12112_24_gram390
private theorem box12112_24_gram386_checked : box12112_24_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram386_run box12112_24_gram386_left_eq box12112_24_gram386_right_eq box12112_24_gram387_checked box12112_24_gram390_checked

private def box12112_24_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram385_right.bind (run row12112Orientation.signs 6 0x928393629271728353822130))).map Grid.toRows)
private def box12112_24_gram393_run0 : Option (Grid 12) := box12112_24_gram393_run0Rows.map Grid.ofRows
private theorem box12112_24_gram393_run0_eq : (box12112_24_gram385_right.bind (run row12112Orientation.signs 6 0x928393629271728353822130)) = box12112_24_gram393_run0 := by decide +kernel

private theorem box12112_24_gram393_run : box12112_24_gram385_right.bind (run row12112Orientation.signs 6 0x928393629271728353822130) = box12112_24_gram393_run0 :=
  box12112_24_gram393_run0_eq

private def box12112_24_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram393_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram393_left : Option (Grid 12) := box12112_24_gram393_leftRows.map Grid.ofRows
private theorem box12112_24_gram393_left_eq : splitChild? row12112Orientation.signs box12112_24_gram393_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram393_left := by decide +kernel

private def box12112_24_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram393_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram393_right : Option (Grid 12) := box12112_24_gram393_rightRows.map Grid.ofRows
private theorem box12112_24_gram393_right_eq : splitChild? row12112Orientation.signs box12112_24_gram393_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram393_right := by decide +kernel

private def box12112_24_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram393_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532))).map Grid.toRows)
private def box12112_24_gram394_run0 : Option (Grid 12) := box12112_24_gram394_run0Rows.map Grid.ofRows
private theorem box12112_24_gram394_run0_eq : (box12112_24_gram393_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532)) = box12112_24_gram394_run0 := by decide +kernel

private theorem box12112_24_gram394_run : box12112_24_gram393_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532) = box12112_24_gram394_run0 :=
  box12112_24_gram394_run0_eq

def box12112_24_gram394 : Tree 12 := .close 11 0x98628652659882969286928595639562936286326532
private theorem box12112_24_gram394_checked : box12112_24_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram394_run (by decide +kernel)

private def box12112_24_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram393_right.bind (run row12112Orientation.signs 2 0x65326032))).map Grid.toRows)
private def box12112_24_gram395_run0 : Option (Grid 12) := box12112_24_gram395_run0Rows.map Grid.ofRows
private theorem box12112_24_gram395_run0_eq : (box12112_24_gram393_right.bind (run row12112Orientation.signs 2 0x65326032)) = box12112_24_gram395_run0 := by decide +kernel

private theorem box12112_24_gram395_run : box12112_24_gram393_right.bind (run row12112Orientation.signs 2 0x65326032) = box12112_24_gram395_run0 :=
  box12112_24_gram395_run0_eq

private def box12112_24_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram395_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram395_left : Option (Grid 12) := box12112_24_gram395_leftRows.map Grid.ofRows
private theorem box12112_24_gram395_left_eq : splitChild? row12112Orientation.signs box12112_24_gram395_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram395_left := by decide +kernel

private def box12112_24_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram395_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram395_right : Option (Grid 12) := box12112_24_gram395_rightRows.map Grid.ofRows
private theorem box12112_24_gram395_right_eq : splitChild? row12112Orientation.signs box12112_24_gram395_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram395_right := by decide +kernel

private def box12112_24_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram395_left.bind (run row12112Orientation.signs 9 0x829692859563958293629286928353828632))).map Grid.toRows)
private def box12112_24_gram396_run0 : Option (Grid 12) := box12112_24_gram396_run0Rows.map Grid.ofRows
private theorem box12112_24_gram396_run0_eq : (box12112_24_gram395_left.bind (run row12112Orientation.signs 9 0x829692859563958293629286928353828632)) = box12112_24_gram396_run0 := by decide +kernel

private theorem box12112_24_gram396_run : box12112_24_gram395_left.bind (run row12112Orientation.signs 9 0x829692859563958293629286928353828632) = box12112_24_gram396_run0 :=
  box12112_24_gram396_run0_eq

def box12112_24_gram396 : Tree 12 := .close 9 0x829692859563958293629286928353828632
private theorem box12112_24_gram396_checked : box12112_24_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram396_run (by decide +kernel)

private def box12112_24_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram395_right.bind (run row12112Orientation.signs 16 0x8431842143214296928692859563648095824031438165825382863281328032))).map Grid.toRows)
private def box12112_24_gram397_run0 : Option (Grid 12) := box12112_24_gram397_run0Rows.map Grid.ofRows
private theorem box12112_24_gram397_run0_eq : (box12112_24_gram395_right.bind (run row12112Orientation.signs 16 0x8431842143214296928692859563648095824031438165825382863281328032)) = box12112_24_gram397_run0 := by decide +kernel

private theorem box12112_24_gram397_run : box12112_24_gram395_right.bind (run row12112Orientation.signs 16 0x8431842143214296928692859563648095824031438165825382863281328032) = box12112_24_gram397_run0 :=
  box12112_24_gram397_run0_eq

def box12112_24_gram397 : Tree 12 := .close 16 0x8431842143214296928692859563648095824031438165825382863281328032
private theorem box12112_24_gram397_checked : box12112_24_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram397_run (by decide +kernel)

def box12112_24_gram395 : Tree 12 := .split 2 0x65326032 2 8 (-106133392324147) box12112_24_gram396 box12112_24_gram397
private theorem box12112_24_gram395_checked : box12112_24_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram393_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram395_run box12112_24_gram395_left_eq box12112_24_gram395_right_eq box12112_24_gram396_checked box12112_24_gram397_checked

def box12112_24_gram393 : Tree 12 := .split 6 0x928393629271728353822130 3 6 (-63487257202944) box12112_24_gram394 box12112_24_gram395
private theorem box12112_24_gram393_checked : box12112_24_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram393_run box12112_24_gram393_left_eq box12112_24_gram393_right_eq box12112_24_gram394_checked box12112_24_gram395_checked

def box12112_24_gram385 : Tree 12 := .split 0 0x0 2 3 (42535658908572) box12112_24_gram386 box12112_24_gram393
private theorem box12112_24_gram385_checked : box12112_24_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram385_run box12112_24_gram385_left_eq box12112_24_gram385_right_eq box12112_24_gram386_checked box12112_24_gram393_checked

private def box12112_24_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram384_right.bind (run row12112Orientation.signs 4 0x9286863242858652))).map Grid.toRows)
private def box12112_24_gram398_run0 : Option (Grid 12) := box12112_24_gram398_run0Rows.map Grid.ofRows
private theorem box12112_24_gram398_run0_eq : (box12112_24_gram384_right.bind (run row12112Orientation.signs 4 0x9286863242858652)) = box12112_24_gram398_run0 := by decide +kernel

private theorem box12112_24_gram398_run : box12112_24_gram384_right.bind (run row12112Orientation.signs 4 0x9286863242858652) = box12112_24_gram398_run0 :=
  box12112_24_gram398_run0_eq

private def box12112_24_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram398_run0 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram398_left : Option (Grid 12) := box12112_24_gram398_leftRows.map Grid.ofRows
private theorem box12112_24_gram398_left_eq : splitChild? row12112Orientation.signs box12112_24_gram398_run0 0 0 2 3 (42535658908572) false = box12112_24_gram398_left := by decide +kernel

private def box12112_24_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram398_run0 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram398_right : Option (Grid 12) := box12112_24_gram398_rightRows.map Grid.ofRows
private theorem box12112_24_gram398_right_eq : splitChild? row12112Orientation.signs box12112_24_gram398_run0 0 0 2 3 (42535658908572) true = box12112_24_gram398_right := by decide +kernel

private def box12112_24_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram398_left.bind (run row12112Orientation.signs 23 0x81646483843284314231431042964031648043104381403192839362813243812180928381639362863261322130))).map Grid.toRows)
private def box12112_24_gram399_run0 : Option (Grid 12) := box12112_24_gram399_run0Rows.map Grid.ofRows
private theorem box12112_24_gram399_run0_eq : (box12112_24_gram398_left.bind (run row12112Orientation.signs 23 0x81646483843284314231431042964031648043104381403192839362813243812180928381639362863261322130)) = box12112_24_gram399_run0 := by decide +kernel

private theorem box12112_24_gram399_run : box12112_24_gram398_left.bind (run row12112Orientation.signs 23 0x81646483843284314231431042964031648043104381403192839362813243812180928381639362863261322130) = box12112_24_gram399_run0 :=
  box12112_24_gram399_run0_eq

def box12112_24_gram399 : Tree 12 := .close 23 0x81646483843284314231431042964031648043104381403192839362813243812180928381639362863261322130
private theorem box12112_24_gram399_checked : box12112_24_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram399_run (by decide +kernel)

private def box12112_24_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_24_gram400_run0 : Option (Grid 12) := box12112_24_gram400_run0Rows.map Grid.ofRows
private theorem box12112_24_gram400_run0_eq : (box12112_24_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_24_gram400_run0 := by decide +kernel

private theorem box12112_24_gram400_run : box12112_24_gram398_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_24_gram400_run0 :=
  box12112_24_gram400_run0_eq

def box12112_24_gram400 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_24_gram400_checked : box12112_24_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram400_run (by decide +kernel)

def box12112_24_gram398 : Tree 12 := .split 4 0x9286863242858652 2 3 (42535658908572) box12112_24_gram399 box12112_24_gram400
private theorem box12112_24_gram398_checked : box12112_24_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram398_run box12112_24_gram398_left_eq box12112_24_gram398_right_eq box12112_24_gram399_checked box12112_24_gram400_checked

def box12112_24_gram384 : Tree 12 := .split 2 0x61306032 2 8 (-94769787918477) box12112_24_gram385 box12112_24_gram398
private theorem box12112_24_gram384_checked : box12112_24_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram384_run box12112_24_gram384_left_eq box12112_24_gram384_right_eq box12112_24_gram385_checked box12112_24_gram398_checked

private def box12112_24_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_24_gram401_run0 : Option (Grid 12) := box12112_24_gram401_run0Rows.map Grid.ofRows
private theorem box12112_24_gram401_run0_eq : (box12112_24_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_24_gram401_run0 := by decide +kernel

private theorem box12112_24_gram401_run : box12112_24_gram383_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_24_gram401_run0 :=
  box12112_24_gram401_run0_eq

private def box12112_24_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram401_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram401_left : Option (Grid 12) := box12112_24_gram401_leftRows.map Grid.ofRows
private theorem box12112_24_gram401_left_eq : splitChild? row12112Orientation.signs box12112_24_gram401_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram401_left := by decide +kernel

private def box12112_24_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram401_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram401_right : Option (Grid 12) := box12112_24_gram401_rightRows.map Grid.ofRows
private theorem box12112_24_gram401_right_eq : splitChild? row12112Orientation.signs box12112_24_gram401_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram401_right := by decide +kernel

private theorem box12112_24_gram402_run : box12112_24_gram401_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram401_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram401_left

private def box12112_24_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram401_left 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram402_left : Option (Grid 12) := box12112_24_gram402_leftRows.map Grid.ofRows
private theorem box12112_24_gram402_left_eq : splitChild? row12112Orientation.signs box12112_24_gram401_left 0 0 2 3 (42535658908572) false = box12112_24_gram402_left := by decide +kernel

private def box12112_24_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram401_left 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram402_right : Option (Grid 12) := box12112_24_gram402_rightRows.map Grid.ofRows
private theorem box12112_24_gram402_right_eq : splitChild? row12112Orientation.signs box12112_24_gram401_left 0 0 2 3 (42535658908572) true = box12112_24_gram402_right := by decide +kernel

private def box12112_24_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram402_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b83243819283b173b263b3729362653281329286b276768372838163538251628632613260322130))).map Grid.toRows)
private def box12112_24_gram403_run0 : Option (Grid 12) := box12112_24_gram403_run0Rows.map Grid.ofRows
private theorem box12112_24_gram403_run0_eq : (box12112_24_gram402_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b83243819283b173b263b3729362653281329286b276768372838163538251628632613260322130)) = box12112_24_gram403_run0 := by decide +kernel

private def box12112_24_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram403_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263))).map Grid.toRows)
private def box12112_24_gram403_run32 : Option (Grid 12) := box12112_24_gram403_run32Rows.map Grid.ofRows
private theorem box12112_24_gram403_run32_eq : (box12112_24_gram403_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263)) = box12112_24_gram403_run32 := by decide +kernel

private def box12112_24_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram403_run32.bind (run row12112Orientation.signs 15 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163))).map Grid.toRows)
private def box12112_24_gram403_run64 : Option (Grid 12) := box12112_24_gram403_run64Rows.map Grid.ofRows
private theorem box12112_24_gram403_run64_eq : (box12112_24_gram403_run32.bind (run row12112Orientation.signs 15 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163)) = box12112_24_gram403_run64 := by decide +kernel

private theorem box12112_24_gram403_run : box12112_24_gram402_left.bind (run row12112Orientation.signs 79 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b83243819283b173b263b3729362653281329286b276768372838163538251628632613260322130) = box12112_24_gram403_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b83243819283b173b263b3729362653281329286b276768372838163538251628632613260322130 box12112_24_gram403_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263 box12112_24_gram403_run32_eq (box12112_24_gram403_run64_eq))

def box12112_24_gram403 : Tree 12 := .close 79 0xb1a4a154b432b1325132432154bab38742965386928686b3b873b2635163b45364534253b832b5326532431054bab3874296538686b3b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b83243819283b173b263b3729362653281329286b276768372838163538251628632613260322130
private theorem box12112_24_gram403_checked : box12112_24_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram403_run (by decide +kernel)

private def box12112_24_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram402_right.bind (run row12112Orientation.signs 8 0x51329271728381635162863261322130))).map Grid.toRows)
private def box12112_24_gram404_run0 : Option (Grid 12) := box12112_24_gram404_run0Rows.map Grid.ofRows
private theorem box12112_24_gram404_run0_eq : (box12112_24_gram402_right.bind (run row12112Orientation.signs 8 0x51329271728381635162863261322130)) = box12112_24_gram404_run0 := by decide +kernel

private theorem box12112_24_gram404_run : box12112_24_gram402_right.bind (run row12112Orientation.signs 8 0x51329271728381635162863261322130) = box12112_24_gram404_run0 :=
  box12112_24_gram404_run0_eq

private def box12112_24_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram404_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram404_left : Option (Grid 12) := box12112_24_gram404_leftRows.map Grid.ofRows
private theorem box12112_24_gram404_left_eq : splitChild? row12112Orientation.signs box12112_24_gram404_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram404_left := by decide +kernel

private def box12112_24_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram404_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram404_right : Option (Grid 12) := box12112_24_gram404_rightRows.map Grid.ofRows
private theorem box12112_24_gram404_right_eq : splitChild? row12112Orientation.signs box12112_24_gram404_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram404_right := by decide +kernel

private def box12112_24_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram404_left.bind (run row12112Orientation.signs 7 0xb376b16576839362653261326032))).map Grid.toRows)
private def box12112_24_gram405_run0 : Option (Grid 12) := box12112_24_gram405_run0Rows.map Grid.ofRows
private theorem box12112_24_gram405_run0_eq : (box12112_24_gram404_left.bind (run row12112Orientation.signs 7 0xb376b16576839362653261326032)) = box12112_24_gram405_run0 := by decide +kernel

private theorem box12112_24_gram405_run : box12112_24_gram404_left.bind (run row12112Orientation.signs 7 0xb376b16576839362653261326032) = box12112_24_gram405_run0 :=
  box12112_24_gram405_run0_eq

private def box12112_24_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram405_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram405_left : Option (Grid 12) := box12112_24_gram405_leftRows.map Grid.ofRows
private theorem box12112_24_gram405_left_eq : splitChild? row12112Orientation.signs box12112_24_gram405_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram405_left := by decide +kernel

private def box12112_24_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram405_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram405_right : Option (Grid 12) := box12112_24_gram405_rightRows.map Grid.ofRows
private theorem box12112_24_gram405_right_eq : splitChild? row12112Orientation.signs box12112_24_gram405_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram405_right := by decide +kernel

private def box12112_24_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram405_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632))).map Grid.toRows)
private def box12112_24_gram406_run0 : Option (Grid 12) := box12112_24_gram406_run0Rows.map Grid.ofRows
private theorem box12112_24_gram406_run0_eq : (box12112_24_gram405_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632)) = box12112_24_gram406_run0 := by decide +kernel

private theorem box12112_24_gram406_run : box12112_24_gram405_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632) = box12112_24_gram406_run0 :=
  box12112_24_gram406_run0_eq

private def box12112_24_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram406_run0 0 0 2 3 (50509407620629) false).map Grid.toRows)
private def box12112_24_gram406_left : Option (Grid 12) := box12112_24_gram406_leftRows.map Grid.ofRows
private theorem box12112_24_gram406_left_eq : splitChild? row12112Orientation.signs box12112_24_gram406_run0 0 0 2 3 (50509407620629) false = box12112_24_gram406_left := by decide +kernel

private def box12112_24_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram406_run0 0 0 2 3 (50509407620629) true).map Grid.toRows)
private def box12112_24_gram406_right : Option (Grid 12) := box12112_24_gram406_rightRows.map Grid.ofRows
private theorem box12112_24_gram406_right_eq : splitChild? row12112Orientation.signs box12112_24_gram406_run0 0 0 2 3 (50509407620629) true = box12112_24_gram406_right := by decide +kernel

private def box12112_24_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram406_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130))).map Grid.toRows)
private def box12112_24_gram407_run0 : Option (Grid 12) := box12112_24_gram407_run0Rows.map Grid.ofRows
private theorem box12112_24_gram407_run0_eq : (box12112_24_gram406_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130)) = box12112_24_gram407_run0 := by decide +kernel

private theorem box12112_24_gram407_run : box12112_24_gram406_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130) = box12112_24_gram407_run0 :=
  box12112_24_gram407_run0_eq

def box12112_24_gram407 : Tree 12 := .close 14 0x21b7b1a5a194b563b2636582538291825182b3728632813271322130
private theorem box12112_24_gram407_checked : box12112_24_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram407_run (by decide +kernel)

private def box12112_24_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram406_right.bind (run row12112Orientation.signs 19 0x621061b7b1a5a1947683b563538291825182b37286326532b132813271326132513260322130))).map Grid.toRows)
private def box12112_24_gram408_run0 : Option (Grid 12) := box12112_24_gram408_run0Rows.map Grid.ofRows
private theorem box12112_24_gram408_run0_eq : (box12112_24_gram406_right.bind (run row12112Orientation.signs 19 0x621061b7b1a5a1947683b563538291825182b37286326532b132813271326132513260322130)) = box12112_24_gram408_run0 := by decide +kernel

private theorem box12112_24_gram408_run : box12112_24_gram406_right.bind (run row12112Orientation.signs 19 0x621061b7b1a5a1947683b563538291825182b37286326532b132813271326132513260322130) = box12112_24_gram408_run0 :=
  box12112_24_gram408_run0_eq

def box12112_24_gram408 : Tree 12 := .close 19 0x621061b7b1a5a1947683b563538291825182b37286326532b132813271326132513260322130
private theorem box12112_24_gram408_checked : box12112_24_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram408_run (by decide +kernel)

def box12112_24_gram406 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632 2 3 (50509407620629) box12112_24_gram407 box12112_24_gram408
private theorem box12112_24_gram406_checked : box12112_24_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram405_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram406_run box12112_24_gram406_left_eq box12112_24_gram406_right_eq box12112_24_gram407_checked box12112_24_gram408_checked

private def box12112_24_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram405_right.bind (run row12112Orientation.signs 27 0x614364324381846143614251648043105496619484534031648043104031956395824381428592836582538291825182863281328032))).map Grid.toRows)
private def box12112_24_gram409_run0 : Option (Grid 12) := box12112_24_gram409_run0Rows.map Grid.ofRows
private theorem box12112_24_gram409_run0_eq : (box12112_24_gram405_right.bind (run row12112Orientation.signs 27 0x614364324381846143614251648043105496619484534031648043104031956395824381428592836582538291825182863281328032)) = box12112_24_gram409_run0 := by decide +kernel

private theorem box12112_24_gram409_run : box12112_24_gram405_right.bind (run row12112Orientation.signs 27 0x614364324381846143614251648043105496619484534031648043104031956395824381428592836582538291825182863281328032) = box12112_24_gram409_run0 :=
  box12112_24_gram409_run0_eq

def box12112_24_gram409 : Tree 12 := .close 27 0x614364324381846143614251648043105496619484534031648043104031956395824381428592836582538291825182863281328032
private theorem box12112_24_gram409_checked : box12112_24_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram409_run (by decide +kernel)

def box12112_24_gram405 : Tree 12 := .split 7 0xb376b16576839362653261326032 2 8 (-106133392324147) box12112_24_gram406 box12112_24_gram409
private theorem box12112_24_gram405_checked : box12112_24_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram405_run box12112_24_gram405_left_eq box12112_24_gram405_right_eq box12112_24_gram406_checked box12112_24_gram409_checked

private def box12112_24_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram404_right.bind (run row12112Orientation.signs 8 0xb263b372b276b1657683936286326032))).map Grid.toRows)
private def box12112_24_gram410_run0 : Option (Grid 12) := box12112_24_gram410_run0Rows.map Grid.ofRows
private theorem box12112_24_gram410_run0_eq : (box12112_24_gram404_right.bind (run row12112Orientation.signs 8 0xb263b372b276b1657683936286326032)) = box12112_24_gram410_run0 := by decide +kernel

private theorem box12112_24_gram410_run : box12112_24_gram404_right.bind (run row12112Orientation.signs 8 0xb263b372b276b1657683936286326032) = box12112_24_gram410_run0 :=
  box12112_24_gram410_run0_eq

private def box12112_24_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram410_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram410_left : Option (Grid 12) := box12112_24_gram410_leftRows.map Grid.ofRows
private theorem box12112_24_gram410_left_eq : splitChild? row12112Orientation.signs box12112_24_gram410_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram410_left := by decide +kernel

private def box12112_24_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram410_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram410_right : Option (Grid 12) := box12112_24_gram410_rightRows.map Grid.ofRows
private theorem box12112_24_gram410_right_eq : splitChild? row12112Orientation.signs box12112_24_gram410_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram410_right := by decide +kernel

private def box12112_24_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram410_left.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b832b263b372b263b372653292867283b2635382b3728632))).map Grid.toRows)
private def box12112_24_gram411_run0 : Option (Grid 12) := box12112_24_gram411_run0Rows.map Grid.ofRows
private theorem box12112_24_gram411_run0_eq : (box12112_24_gram410_left.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b832b263b372b263b372653292867283b2635382b3728632)) = box12112_24_gram411_run0 := by decide +kernel

private theorem box12112_24_gram411_run : box12112_24_gram410_left.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b832b263b372b263b372653292867283b2635382b3728632) = box12112_24_gram411_run0 :=
  box12112_24_gram411_run0_eq

private def box12112_24_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram411_run0 0 0 2 3 (50509407620629) false).map Grid.toRows)
private def box12112_24_gram411_left : Option (Grid 12) := box12112_24_gram411_leftRows.map Grid.ofRows
private theorem box12112_24_gram411_left_eq : splitChild? row12112Orientation.signs box12112_24_gram411_run0 0 0 2 3 (50509407620629) false = box12112_24_gram411_left := by decide +kernel

private def box12112_24_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram411_run0 0 0 2 3 (50509407620629) true).map Grid.toRows)
private def box12112_24_gram411_right : Option (Grid 12) := box12112_24_gram411_rightRows.map Grid.ofRows
private theorem box12112_24_gram411_right_eq : splitChild? row12112Orientation.signs box12112_24_gram411_run0 0 0 2 3 (50509407620629) true = box12112_24_gram411_right := by decide +kernel

private def box12112_24_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram411_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_24_gram412_run0 : Option (Grid 12) := box12112_24_gram412_run0Rows.map Grid.ofRows
private theorem box12112_24_gram412_run0_eq : (box12112_24_gram411_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_24_gram412_run0 := by decide +kernel

private theorem box12112_24_gram412_run : box12112_24_gram411_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_24_gram412_run0 :=
  box12112_24_gram412_run0_eq

def box12112_24_gram412 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_24_gram412_checked : box12112_24_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram412_run (by decide +kernel)

private def box12112_24_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram411_right.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5a1947283b563b2636582538291825182b372a15286326532b1328132713251322130))).map Grid.toRows)
private def box12112_24_gram413_run0 : Option (Grid 12) := box12112_24_gram413_run0Rows.map Grid.ofRows
private theorem box12112_24_gram413_run0_eq : (box12112_24_gram411_right.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5a1947283b563b2636582538291825182b372a15286326532b1328132713251322130)) = box12112_24_gram413_run0 := by decide +kernel

private theorem box12112_24_gram413_run : box12112_24_gram411_right.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5a1947283b563b2636582538291825182b372a15286326532b1328132713251322130) = box12112_24_gram413_run0 :=
  box12112_24_gram413_run0_eq

def box12112_24_gram413 : Tree 12 := .close 22 0xb172713272b1b271b1a5a1947283b563b2636582538291825182b372a15286326532b1328132713251322130
private theorem box12112_24_gram413_checked : box12112_24_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram413_run (by decide +kernel)

def box12112_24_gram411 : Tree 12 := .split 18 0xa285a8b5b873b563b263b372b832b263b372b263b372653292867283b2635382b3728632 2 3 (50509407620629) box12112_24_gram412 box12112_24_gram413
private theorem box12112_24_gram411_checked : box12112_24_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram411_run box12112_24_gram411_left_eq box12112_24_gram411_right_eq box12112_24_gram412_checked box12112_24_gram413_checked

private def box12112_24_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram410_right.bind (run row12112Orientation.signs 32 0x8641843143214310421042969286619486b3b873403164804310b387b8738073b86370634031b38776b3b873b86343817081b3879283b873b8639182b37286328132))).map Grid.toRows)
private def box12112_24_gram414_run0 : Option (Grid 12) := box12112_24_gram414_run0Rows.map Grid.ofRows
private theorem box12112_24_gram414_run0_eq : (box12112_24_gram410_right.bind (run row12112Orientation.signs 32 0x8641843143214310421042969286619486b3b873403164804310b387b8738073b86370634031b38776b3b873b86343817081b3879283b873b8639182b37286328132)) = box12112_24_gram414_run0 := by decide +kernel

private def box12112_24_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram414_run0.bind (run row12112Orientation.signs 1 0x8641))).map Grid.toRows)
private def box12112_24_gram414_run32 : Option (Grid 12) := box12112_24_gram414_run32Rows.map Grid.ofRows
private theorem box12112_24_gram414_run32_eq : (box12112_24_gram414_run0.bind (run row12112Orientation.signs 1 0x8641)) = box12112_24_gram414_run32 := by decide +kernel

private theorem box12112_24_gram414_run : box12112_24_gram410_right.bind (run row12112Orientation.signs 33 0x8641843143214310421042969286619486b3b873403164804310b387b8738073b86370634031b38776b3b873b86343817081b3879283b873b8639182b37286328132) = box12112_24_gram414_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x8641843143214310421042969286619486b3b873403164804310b387b8738073b86370634031b38776b3b873b86343817081b3879283b873b8639182b37286328132 box12112_24_gram414_run0_eq (box12112_24_gram414_run32_eq)

def box12112_24_gram414 : Tree 12 := .close 33 0x8641843143214310421042969286619486b3b873403164804310b387b8738073b86370634031b38776b3b873b86343817081b3879283b873b8639182b37286328132
private theorem box12112_24_gram414_checked : box12112_24_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram410_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram414_run (by decide +kernel)

def box12112_24_gram410 : Tree 12 := .split 8 0xb263b372b276b1657683936286326032 2 8 (-106133392324147) box12112_24_gram411 box12112_24_gram414
private theorem box12112_24_gram410_checked : box12112_24_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram410_run box12112_24_gram410_left_eq box12112_24_gram410_right_eq box12112_24_gram411_checked box12112_24_gram414_checked

def box12112_24_gram404 : Tree 12 := .split 8 0x51329271728381635162863261322130 3 6 (-39844379883108) box12112_24_gram405 box12112_24_gram410
private theorem box12112_24_gram404_checked : box12112_24_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram404_run box12112_24_gram404_left_eq box12112_24_gram404_right_eq box12112_24_gram405_checked box12112_24_gram410_checked

def box12112_24_gram402 : Tree 12 := .split 0 0x0 2 3 (42535658908572) box12112_24_gram403 box12112_24_gram404
private theorem box12112_24_gram402_checked : box12112_24_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram402_run box12112_24_gram402_left_eq box12112_24_gram402_right_eq box12112_24_gram403_checked box12112_24_gram404_checked

private def box12112_24_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_24_gram415_run0 : Option (Grid 12) := box12112_24_gram415_run0Rows.map Grid.ofRows
private theorem box12112_24_gram415_run0_eq : (box12112_24_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_24_gram415_run0 := by decide +kernel

private theorem box12112_24_gram415_run : box12112_24_gram401_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_24_gram415_run0 :=
  box12112_24_gram415_run0_eq

private def box12112_24_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram415_run0 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram415_left : Option (Grid 12) := box12112_24_gram415_leftRows.map Grid.ofRows
private theorem box12112_24_gram415_left_eq : splitChild? row12112Orientation.signs box12112_24_gram415_run0 0 0 2 3 (42535658908572) false = box12112_24_gram415_left := by decide +kernel

private def box12112_24_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram415_run0 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram415_right : Option (Grid 12) := box12112_24_gram415_rightRows.map Grid.ofRows
private theorem box12112_24_gram415_right_eq : splitChild? row12112Orientation.signs box12112_24_gram415_run0 0 0 2 3 (42535658908572) true = box12112_24_gram415_right := by decide +kernel

private def box12112_24_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram415_left.bind (run row12112Orientation.signs 14 0x32b772b6b27676837283b2738263b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_24_gram416_run0 : Option (Grid 12) := box12112_24_gram416_run0Rows.map Grid.ofRows
private theorem box12112_24_gram416_run0_eq : (box12112_24_gram415_left.bind (run row12112Orientation.signs 14 0x32b772b6b27676837283b2738263b372863263b7b276768372838632)) = box12112_24_gram416_run0 := by decide +kernel

private theorem box12112_24_gram416_run : box12112_24_gram415_left.bind (run row12112Orientation.signs 14 0x32b772b6b27676837283b2738263b372863263b7b276768372838632) = box12112_24_gram416_run0 :=
  box12112_24_gram416_run0_eq

def box12112_24_gram416 : Tree 12 := .close 14 0x32b772b6b27676837283b2738263b372863263b7b276768372838632
private theorem box12112_24_gram416_checked : box12112_24_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram416_run (by decide +kernel)

private def box12112_24_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram415_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_24_gram417_run0 : Option (Grid 12) := box12112_24_gram417_run0Rows.map Grid.ofRows
private theorem box12112_24_gram417_run0_eq : (box12112_24_gram415_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_24_gram417_run0 := by decide +kernel

private theorem box12112_24_gram417_run : box12112_24_gram415_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_24_gram417_run0 :=
  box12112_24_gram417_run0_eq

def box12112_24_gram417 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_24_gram417_checked : box12112_24_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram417_run (by decide +kernel)

def box12112_24_gram415 : Tree 12 := .split 3 0x863242858652 2 3 (42535658908572) box12112_24_gram416 box12112_24_gram417
private theorem box12112_24_gram415_checked : box12112_24_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram415_run box12112_24_gram415_left_eq box12112_24_gram415_right_eq box12112_24_gram416_checked box12112_24_gram417_checked

def box12112_24_gram401 : Tree 12 := .split 3 0x865265326130 2 8 (-94769787918477) box12112_24_gram402 box12112_24_gram415
private theorem box12112_24_gram401_checked : box12112_24_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram401_run box12112_24_gram401_left_eq box12112_24_gram401_right_eq box12112_24_gram402_checked box12112_24_gram415_checked

def box12112_24_gram383 : Tree 12 := .split 3 0x865265326032 3 6 (-51665818543026) box12112_24_gram384 box12112_24_gram401
theorem box12112_24_gram383_checked : box12112_24_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram383_run box12112_24_gram383_left_eq box12112_24_gram383_right_eq box12112_24_gram384_checked box12112_24_gram401_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
