module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.Bounds

/-! # Gram checks for row 23069 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23069_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram0_left.bind (run row23069Orientation.signs 23 0x21303210215370323210213032102153213032102153213032102153213032102153213032109183215321303210))).map Grid.toRows)
private def box23069_11_gram1_run0 : Option (Grid 12) := box23069_11_gram1_run0Rows.map Grid.ofRows
private theorem box23069_11_gram1_run0_eq : (box23069_11_gram0_left.bind (run row23069Orientation.signs 23 0x21303210215370323210213032102153213032102153213032102153213032102153213032109183215321303210)) = box23069_11_gram1_run0 := by decide +kernel

private theorem box23069_11_gram1_run : box23069_11_gram0_left.bind (run row23069Orientation.signs 23 0x21303210215370323210213032102153213032102153213032102153213032102153213032109183215321303210) = box23069_11_gram1_run0 :=
  box23069_11_gram1_run0_eq

private def box23069_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram1_run0 0 0 9 10 (98551031206998) false).map Grid.toRows)
private def box23069_11_gram1_left : Option (Grid 12) := box23069_11_gram1_leftRows.map Grid.ofRows
private theorem box23069_11_gram1_left_eq : splitChild? row23069Orientation.signs box23069_11_gram1_run0 0 0 9 10 (98551031206998) false = box23069_11_gram1_left := by decide +kernel

private def box23069_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram1_run0 0 0 9 10 (98551031206998) true).map Grid.toRows)
private def box23069_11_gram1_right : Option (Grid 12) := box23069_11_gram1_rightRows.map Grid.ofRows
private theorem box23069_11_gram1_right_eq : splitChild? row23069Orientation.signs box23069_11_gram1_run0 0 0 9 10 (98551031206998) true = box23069_11_gram1_right := by decide +kernel

private theorem box23069_11_gram2_run : box23069_11_gram1_left.bind (run row23069Orientation.signs 0 0x0) = box23069_11_gram1_left :=
  run_from_zero row23069Orientation.signs 0 box23069_11_gram1_left

private def box23069_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram1_left 0 0 8 9 (74830063046596) false).map Grid.toRows)
private def box23069_11_gram2_left : Option (Grid 12) := box23069_11_gram2_leftRows.map Grid.ofRows
private theorem box23069_11_gram2_left_eq : splitChild? row23069Orientation.signs box23069_11_gram1_left 0 0 8 9 (74830063046596) false = box23069_11_gram2_left := by decide +kernel

private def box23069_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram1_left 0 0 8 9 (74830063046596) true).map Grid.toRows)
private def box23069_11_gram2_right : Option (Grid 12) := box23069_11_gram2_rightRows.map Grid.ofRows
private theorem box23069_11_gram2_right_eq : splitChild? row23069Orientation.signs box23069_11_gram1_left 0 0 8 9 (74830063046596) true = box23069_11_gram2_right := by decide +kernel

private def box23069_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram2_left.bind (run row23069Orientation.signs 20 0x91a8a1948194a19398a191a8a198a194a983a3b8b3a8a3b8b3a8b3988193a3b8b9a8b39891849183))).map Grid.toRows)
private def box23069_11_gram3_run0 : Option (Grid 12) := box23069_11_gram3_run0Rows.map Grid.ofRows
private theorem box23069_11_gram3_run0_eq : (box23069_11_gram2_left.bind (run row23069Orientation.signs 20 0x91a8a1948194a19398a191a8a198a194a983a3b8b3a8a3b8b3a8b3988193a3b8b9a8b39891849183)) = box23069_11_gram3_run0 := by decide +kernel

private theorem box23069_11_gram3_run : box23069_11_gram2_left.bind (run row23069Orientation.signs 20 0x91a8a1948194a19398a191a8a198a194a983a3b8b3a8a3b8b3a8b3988193a3b8b9a8b39891849183) = box23069_11_gram3_run0 :=
  box23069_11_gram3_run0_eq

def box23069_11_gram3 : Tree 12 := .close 20 0x91a8a1948194a19398a191a8a198a194a983a3b8b3a8a3b8b3a8b3988193a3b8b9a8b39891849183
private theorem box23069_11_gram3_checked : box23069_11_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram3_run (by decide +kernel)

private theorem box23069_11_gram4_run : box23069_11_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_11_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_11_gram2_right

private def box23069_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram2_right 0 0 9 10 (64213701580300) false).map Grid.toRows)
private def box23069_11_gram4_left : Option (Grid 12) := box23069_11_gram4_leftRows.map Grid.ofRows
private theorem box23069_11_gram4_left_eq : splitChild? row23069Orientation.signs box23069_11_gram2_right 0 0 9 10 (64213701580300) false = box23069_11_gram4_left := by decide +kernel

private def box23069_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram2_right 0 0 9 10 (64213701580300) true).map Grid.toRows)
private def box23069_11_gram4_right : Option (Grid 12) := box23069_11_gram4_rightRows.map Grid.ofRows
private theorem box23069_11_gram4_right_eq : splitChild? row23069Orientation.signs box23069_11_gram2_right 0 0 9 10 (64213701580300) true = box23069_11_gram4_right := by decide +kernel

private def box23069_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_11_gram5_run0 : Option (Grid 12) := box23069_11_gram5_run0Rows.map Grid.ofRows
private theorem box23069_11_gram5_run0_eq : (box23069_11_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_11_gram5_run0 := by decide +kernel

private theorem box23069_11_gram5_run : box23069_11_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_11_gram5_run0 :=
  box23069_11_gram5_run0_eq

def box23069_11_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_11_gram5_checked : box23069_11_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram5_run (by decide +kernel)

private def box23069_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram4_right.bind (run row23069Orientation.signs 1 0x92a7))).map Grid.toRows)
private def box23069_11_gram6_run0 : Option (Grid 12) := box23069_11_gram6_run0Rows.map Grid.ofRows
private theorem box23069_11_gram6_run0_eq : (box23069_11_gram4_right.bind (run row23069Orientation.signs 1 0x92a7)) = box23069_11_gram6_run0 := by decide +kernel

private theorem box23069_11_gram6_run : box23069_11_gram4_right.bind (run row23069Orientation.signs 1 0x92a7) = box23069_11_gram6_run0 :=
  box23069_11_gram6_run0_eq

private def box23069_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram6_run0 0 0 8 9 (95368152781448) false).map Grid.toRows)
private def box23069_11_gram6_left : Option (Grid 12) := box23069_11_gram6_leftRows.map Grid.ofRows
private theorem box23069_11_gram6_left_eq : splitChild? row23069Orientation.signs box23069_11_gram6_run0 0 0 8 9 (95368152781448) false = box23069_11_gram6_left := by decide +kernel

private def box23069_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram6_run0 0 0 8 9 (95368152781448) true).map Grid.toRows)
private def box23069_11_gram6_right : Option (Grid 12) := box23069_11_gram6_rightRows.map Grid.ofRows
private theorem box23069_11_gram6_right_eq : splitChild? row23069Orientation.signs box23069_11_gram6_run0 0 0 8 9 (95368152781448) true = box23069_11_gram6_right := by decide +kernel

private def box23069_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram6_left.bind (run row23069Orientation.signs 7 0xb3a8a3b8b3a8a3b8b39891849183))).map Grid.toRows)
private def box23069_11_gram7_run0 : Option (Grid 12) := box23069_11_gram7_run0Rows.map Grid.ofRows
private theorem box23069_11_gram7_run0_eq : (box23069_11_gram6_left.bind (run row23069Orientation.signs 7 0xb3a8a3b8b3a8a3b8b39891849183)) = box23069_11_gram7_run0 := by decide +kernel

private theorem box23069_11_gram7_run : box23069_11_gram6_left.bind (run row23069Orientation.signs 7 0xb3a8a3b8b3a8a3b8b39891849183) = box23069_11_gram7_run0 :=
  box23069_11_gram7_run0_eq

private def box23069_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram7_run0 0 0 9 10 (81382366393649) false).map Grid.toRows)
private def box23069_11_gram7_left : Option (Grid 12) := box23069_11_gram7_leftRows.map Grid.ofRows
private theorem box23069_11_gram7_left_eq : splitChild? row23069Orientation.signs box23069_11_gram7_run0 0 0 9 10 (81382366393649) false = box23069_11_gram7_left := by decide +kernel

private def box23069_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram7_run0 0 0 9 10 (81382366393649) true).map Grid.toRows)
private def box23069_11_gram7_right : Option (Grid 12) := box23069_11_gram7_rightRows.map Grid.ofRows
private theorem box23069_11_gram7_right_eq : splitChild? row23069Orientation.signs box23069_11_gram7_run0 0 0 9 10 (81382366393649) true = box23069_11_gram7_right := by decide +kernel

private def box23069_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram7_left.bind (run row23069Orientation.signs 22 0x107370323271732121303210217371322130321073a9a3b8b3a8217373a9a3b8b3987194918484a974a9b9a8))).map Grid.toRows)
private def box23069_11_gram8_run0 : Option (Grid 12) := box23069_11_gram8_run0Rows.map Grid.ofRows
private theorem box23069_11_gram8_run0_eq : (box23069_11_gram7_left.bind (run row23069Orientation.signs 22 0x107370323271732121303210217371322130321073a9a3b8b3a8217373a9a3b8b3987194918484a974a9b9a8)) = box23069_11_gram8_run0 := by decide +kernel

private theorem box23069_11_gram8_run : box23069_11_gram7_left.bind (run row23069Orientation.signs 22 0x107370323271732121303210217371322130321073a9a3b8b3a8217373a9a3b8b3987194918484a974a9b9a8) = box23069_11_gram8_run0 :=
  box23069_11_gram8_run0_eq

def box23069_11_gram8 : Tree 12 := .close 22 0x107370323271732121303210217371322130321073a9a3b8b3a8217373a9a3b8b3987194918484a974a9b9a8
private theorem box23069_11_gram8_checked : box23069_11_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram8_run (by decide +kernel)

private def box23069_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram7_right.bind (run row23069Orientation.signs 5 0x74a992a7a29792a6a194))).map Grid.toRows)
private def box23069_11_gram9_run0 : Option (Grid 12) := box23069_11_gram9_run0Rows.map Grid.ofRows
private theorem box23069_11_gram9_run0_eq : (box23069_11_gram7_right.bind (run row23069Orientation.signs 5 0x74a992a7a29792a6a194)) = box23069_11_gram9_run0 := by decide +kernel

private theorem box23069_11_gram9_run : box23069_11_gram7_right.bind (run row23069Orientation.signs 5 0x74a992a7a29792a6a194) = box23069_11_gram9_run0 :=
  box23069_11_gram9_run0_eq

private def box23069_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram9_run0 0 0 8 9 (85099107914022) false).map Grid.toRows)
private def box23069_11_gram9_left : Option (Grid 12) := box23069_11_gram9_leftRows.map Grid.ofRows
private theorem box23069_11_gram9_left_eq : splitChild? row23069Orientation.signs box23069_11_gram9_run0 0 0 8 9 (85099107914022) false = box23069_11_gram9_left := by decide +kernel

private def box23069_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram9_run0 0 0 8 9 (85099107914022) true).map Grid.toRows)
private def box23069_11_gram9_right : Option (Grid 12) := box23069_11_gram9_rightRows.map Grid.ofRows
private theorem box23069_11_gram9_right_eq : splitChild? row23069Orientation.signs box23069_11_gram9_run0 0 0 8 9 (85099107914022) true = box23069_11_gram9_right := by decide +kernel

private def box23069_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram9_left.bind (run row23069Orientation.signs 19 0x32a1a271327121307120321073a921a991a8a398a19871947094918484a9a3b8b398a1949183))).map Grid.toRows)
private def box23069_11_gram10_run0 : Option (Grid 12) := box23069_11_gram10_run0Rows.map Grid.ofRows
private theorem box23069_11_gram10_run0_eq : (box23069_11_gram9_left.bind (run row23069Orientation.signs 19 0x32a1a271327121307120321073a921a991a8a398a19871947094918484a9a3b8b398a1949183)) = box23069_11_gram10_run0 := by decide +kernel

private theorem box23069_11_gram10_run : box23069_11_gram9_left.bind (run row23069Orientation.signs 19 0x32a1a271327121307120321073a921a991a8a398a19871947094918484a9a3b8b398a1949183) = box23069_11_gram10_run0 :=
  box23069_11_gram10_run0_eq

def box23069_11_gram10 : Tree 12 := .close 19 0x32a1a271327121307120321073a921a991a8a398a19871947094918484a9a3b8b398a1949183
private theorem box23069_11_gram10_checked : box23069_11_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram10_run (by decide +kernel)

private def box23069_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram9_right.bind (run row23069Orientation.signs 3 0xa3b8b398b9a8))).map Grid.toRows)
private def box23069_11_gram11_run0 : Option (Grid 12) := box23069_11_gram11_run0Rows.map Grid.ofRows
private theorem box23069_11_gram11_run0_eq : (box23069_11_gram9_right.bind (run row23069Orientation.signs 3 0xa3b8b398b9a8)) = box23069_11_gram11_run0 := by decide +kernel

private theorem box23069_11_gram11_run : box23069_11_gram9_right.bind (run row23069Orientation.signs 3 0xa3b8b398b9a8) = box23069_11_gram11_run0 :=
  box23069_11_gram11_run0_eq

private def box23069_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram11_run0 0 0 9 10 (89966698800323) false).map Grid.toRows)
private def box23069_11_gram11_left : Option (Grid 12) := box23069_11_gram11_leftRows.map Grid.ofRows
private theorem box23069_11_gram11_left_eq : splitChild? row23069Orientation.signs box23069_11_gram11_run0 0 0 9 10 (89966698800323) false = box23069_11_gram11_left := by decide +kernel

private def box23069_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram11_run0 0 0 9 10 (89966698800323) true).map Grid.toRows)
private def box23069_11_gram11_right : Option (Grid 12) := box23069_11_gram11_rightRows.map Grid.ofRows
private theorem box23069_11_gram11_right_eq : splitChild? row23069Orientation.signs box23069_11_gram11_run0 0 0 9 10 (89966698800323) true = box23069_11_gram11_right := by decide +kernel

private def box23069_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram11_left.bind (run row23069Orientation.signs 11 0x43212130321043a943a742a721a3a273a23173a9a398))).map Grid.toRows)
private def box23069_11_gram12_run0 : Option (Grid 12) := box23069_11_gram12_run0Rows.map Grid.ofRows
private theorem box23069_11_gram12_run0_eq : (box23069_11_gram11_left.bind (run row23069Orientation.signs 11 0x43212130321043a943a742a721a3a273a23173a9a398)) = box23069_11_gram12_run0 := by decide +kernel

private theorem box23069_11_gram12_run : box23069_11_gram11_left.bind (run row23069Orientation.signs 11 0x43212130321043a943a742a721a3a273a23173a9a398) = box23069_11_gram12_run0 :=
  box23069_11_gram12_run0_eq

def box23069_11_gram12 : Tree 12 := .close 11 0x43212130321043a943a742a721a3a273a23173a9a398
private theorem box23069_11_gram12_checked : box23069_11_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram12_run (by decide +kernel)

private def box23069_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram11_right.bind (run row23069Orientation.signs 26 0xa19891a791a471a4a19491748193914343a2a132713243212130321073a9a3b8b3984297719421a374a9b9a892a7a29792a6a194))).map Grid.toRows)
private def box23069_11_gram13_run0 : Option (Grid 12) := box23069_11_gram13_run0Rows.map Grid.ofRows
private theorem box23069_11_gram13_run0_eq : (box23069_11_gram11_right.bind (run row23069Orientation.signs 26 0xa19891a791a471a4a19491748193914343a2a132713243212130321073a9a3b8b3984297719421a374a9b9a892a7a29792a6a194)) = box23069_11_gram13_run0 := by decide +kernel

private theorem box23069_11_gram13_run : box23069_11_gram11_right.bind (run row23069Orientation.signs 26 0xa19891a791a471a4a19491748193914343a2a132713243212130321073a9a3b8b3984297719421a374a9b9a892a7a29792a6a194) = box23069_11_gram13_run0 :=
  box23069_11_gram13_run0_eq

def box23069_11_gram13 : Tree 12 := .close 26 0xa19891a791a471a4a19491748193914343a2a132713243212130321073a9a3b8b3984297719421a374a9b9a892a7a29792a6a194
private theorem box23069_11_gram13_checked : box23069_11_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram13_run (by decide +kernel)

def box23069_11_gram11 : Tree 12 := .split 3 0xa3b8b398b9a8 9 10 (89966698800323) box23069_11_gram12 box23069_11_gram13
private theorem box23069_11_gram11_checked : box23069_11_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram11_run box23069_11_gram11_left_eq box23069_11_gram11_right_eq box23069_11_gram12_checked box23069_11_gram13_checked

def box23069_11_gram9 : Tree 12 := .split 5 0x74a992a7a29792a6a194 8 9 (85099107914022) box23069_11_gram10 box23069_11_gram11
private theorem box23069_11_gram9_checked : box23069_11_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram9_run box23069_11_gram9_left_eq box23069_11_gram9_right_eq box23069_11_gram10_checked box23069_11_gram11_checked

def box23069_11_gram7 : Tree 12 := .split 7 0xb3a8a3b8b3a8a3b8b39891849183 9 10 (81382366393649) box23069_11_gram8 box23069_11_gram9
private theorem box23069_11_gram7_checked : box23069_11_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram7_run box23069_11_gram7_left_eq box23069_11_gram7_right_eq box23069_11_gram8_checked box23069_11_gram9_checked

private theorem box23069_11_gram14_run : box23069_11_gram6_right.bind (run row23069Orientation.signs 0 0x0) = box23069_11_gram6_right :=
  run_from_zero row23069Orientation.signs 0 box23069_11_gram6_right

private def box23069_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram6_right 0 0 9 10 (81382366393649) false).map Grid.toRows)
private def box23069_11_gram14_left : Option (Grid 12) := box23069_11_gram14_leftRows.map Grid.ofRows
private theorem box23069_11_gram14_left_eq : splitChild? row23069Orientation.signs box23069_11_gram6_right 0 0 9 10 (81382366393649) false = box23069_11_gram14_left := by decide +kernel

private def box23069_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram6_right 0 0 9 10 (81382366393649) true).map Grid.toRows)
private def box23069_11_gram14_right : Option (Grid 12) := box23069_11_gram14_rightRows.map Grid.ofRows
private theorem box23069_11_gram14_right_eq : splitChild? row23069Orientation.signs box23069_11_gram6_right 0 0 9 10 (81382366393649) true = box23069_11_gram14_right := by decide +kernel

private def box23069_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram14_left.bind (run row23069Orientation.signs 3 0x7690709474a9))).map Grid.toRows)
private def box23069_11_gram15_run0 : Option (Grid 12) := box23069_11_gram15_run0Rows.map Grid.ofRows
private theorem box23069_11_gram15_run0_eq : (box23069_11_gram14_left.bind (run row23069Orientation.signs 3 0x7690709474a9)) = box23069_11_gram15_run0 := by decide +kernel

private theorem box23069_11_gram15_run : box23069_11_gram14_left.bind (run row23069Orientation.signs 3 0x7690709474a9) = box23069_11_gram15_run0 :=
  box23069_11_gram15_run0_eq

private def box23069_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram15_run0 0 0 8 9 (105637197648874) false).map Grid.toRows)
private def box23069_11_gram15_left : Option (Grid 12) := box23069_11_gram15_leftRows.map Grid.ofRows
private theorem box23069_11_gram15_left_eq : splitChild? row23069Orientation.signs box23069_11_gram15_run0 0 0 8 9 (105637197648874) false = box23069_11_gram15_left := by decide +kernel

private def box23069_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram15_run0 0 0 8 9 (105637197648874) true).map Grid.toRows)
private def box23069_11_gram15_right : Option (Grid 12) := box23069_11_gram15_rightRows.map Grid.ofRows
private theorem box23069_11_gram15_right_eq : splitChild? row23069Orientation.signs box23069_11_gram15_run0 0 0 8 9 (105637197648874) true = box23069_11_gram15_right := by decide +kernel

private def box23069_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram15_left.bind (run row23069Orientation.signs 8 0x7640403143a9a39843a7a3b8b398b9a8))).map Grid.toRows)
private def box23069_11_gram16_run0 : Option (Grid 12) := box23069_11_gram16_run0Rows.map Grid.ofRows
private theorem box23069_11_gram16_run0_eq : (box23069_11_gram15_left.bind (run row23069Orientation.signs 8 0x7640403143a9a39843a7a3b8b398b9a8)) = box23069_11_gram16_run0 := by decide +kernel

private theorem box23069_11_gram16_run : box23069_11_gram15_left.bind (run row23069Orientation.signs 8 0x7640403143a9a39843a7a3b8b398b9a8) = box23069_11_gram16_run0 :=
  box23069_11_gram16_run0_eq

private def box23069_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram16_run0 0 0 9 10 (72798033986974) false).map Grid.toRows)
private def box23069_11_gram16_left : Option (Grid 12) := box23069_11_gram16_leftRows.map Grid.ofRows
private theorem box23069_11_gram16_left_eq : splitChild? row23069Orientation.signs box23069_11_gram16_run0 0 0 9 10 (72798033986974) false = box23069_11_gram16_left := by decide +kernel

private def box23069_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram16_run0 0 0 9 10 (72798033986974) true).map Grid.toRows)
private def box23069_11_gram16_right : Option (Grid 12) := box23069_11_gram16_rightRows.map Grid.ofRows
private theorem box23069_11_gram16_right_eq : splitChild? row23069Orientation.signs box23069_11_gram16_run0 0 0 9 10 (72798033986974) true = box23069_11_gram16_right := by decide +kernel

private def box23069_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram16_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_11_gram17_run0 : Option (Grid 12) := box23069_11_gram17_run0Rows.map Grid.ofRows
private theorem box23069_11_gram17_run0_eq : (box23069_11_gram16_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_11_gram17_run0 := by decide +kernel

private theorem box23069_11_gram17_run : box23069_11_gram16_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_11_gram17_run0 :=
  box23069_11_gram17_run0_eq

def box23069_11_gram17 : Tree 12 := .close 1 0x74a9
private theorem box23069_11_gram17_checked : box23069_11_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram17_run (by decide +kernel)

private def box23069_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram16_right.bind (run row23069Orientation.signs 15 0x429792a692a4a694a274a2736472423176a964a973a943a9a398429792a6))).map Grid.toRows)
private def box23069_11_gram18_run0 : Option (Grid 12) := box23069_11_gram18_run0Rows.map Grid.ofRows
private theorem box23069_11_gram18_run0_eq : (box23069_11_gram16_right.bind (run row23069Orientation.signs 15 0x429792a692a4a694a274a2736472423176a964a973a943a9a398429792a6)) = box23069_11_gram18_run0 := by decide +kernel

private theorem box23069_11_gram18_run : box23069_11_gram16_right.bind (run row23069Orientation.signs 15 0x429792a692a4a694a274a2736472423176a964a973a943a9a398429792a6) = box23069_11_gram18_run0 :=
  box23069_11_gram18_run0_eq

def box23069_11_gram18 : Tree 12 := .close 15 0x429792a692a4a694a274a2736472423176a964a973a943a9a398429792a6
private theorem box23069_11_gram18_checked : box23069_11_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram18_run (by decide +kernel)

def box23069_11_gram16 : Tree 12 := .split 8 0x7640403143a9a39843a7a3b8b398b9a8 9 10 (72798033986974) box23069_11_gram17 box23069_11_gram18
private theorem box23069_11_gram16_checked : box23069_11_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram16_run box23069_11_gram16_left_eq box23069_11_gram16_right_eq box23069_11_gram17_checked box23069_11_gram18_checked

private def box23069_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram15_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583))).map Grid.toRows)
private def box23069_11_gram19_run0 : Option (Grid 12) := box23069_11_gram19_run0Rows.map Grid.ofRows
private theorem box23069_11_gram19_run0_eq : (box23069_11_gram15_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583)) = box23069_11_gram19_run0 := by decide +kernel

private theorem box23069_11_gram19_run : box23069_11_gram15_right.bind (run row23069Orientation.signs 5 0x65b2b253b398b9a89583) = box23069_11_gram19_run0 :=
  box23069_11_gram19_run0_eq

private def box23069_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram19_run0 0 0 9 10 (72798033986974) false).map Grid.toRows)
private def box23069_11_gram19_left : Option (Grid 12) := box23069_11_gram19_leftRows.map Grid.ofRows
private theorem box23069_11_gram19_left_eq : splitChild? row23069Orientation.signs box23069_11_gram19_run0 0 0 9 10 (72798033986974) false = box23069_11_gram19_left := by decide +kernel

private def box23069_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram19_run0 0 0 9 10 (72798033986974) true).map Grid.toRows)
private def box23069_11_gram19_right : Option (Grid 12) := box23069_11_gram19_rightRows.map Grid.ofRows
private theorem box23069_11_gram19_right_eq : splitChild? row23069Orientation.signs box23069_11_gram19_run0 0 0 9 10 (72798033986974) true = box23069_11_gram19_right := by decide +kernel

private def box23069_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram19_left.bind (run row23069Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box23069_11_gram20_run0 : Option (Grid 12) := box23069_11_gram20_run0Rows.map Grid.ofRows
private theorem box23069_11_gram20_run0_eq : (box23069_11_gram19_left.bind (run row23069Orientation.signs 1 0x74a9)) = box23069_11_gram20_run0 := by decide +kernel

private theorem box23069_11_gram20_run : box23069_11_gram19_left.bind (run row23069Orientation.signs 1 0x74a9) = box23069_11_gram20_run0 :=
  box23069_11_gram20_run0_eq

def box23069_11_gram20 : Tree 12 := .close 1 0x74a9
private theorem box23069_11_gram20_checked : box23069_11_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram20_run (by decide +kernel)

private def box23069_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram19_right.bind (run row23069Orientation.signs 13 0x756265b2b25376a9b39895b676a487a964a9b9a892a7429792a6))).map Grid.toRows)
private def box23069_11_gram21_run0 : Option (Grid 12) := box23069_11_gram21_run0Rows.map Grid.ofRows
private theorem box23069_11_gram21_run0_eq : (box23069_11_gram19_right.bind (run row23069Orientation.signs 13 0x756265b2b25376a9b39895b676a487a964a9b9a892a7429792a6)) = box23069_11_gram21_run0 := by decide +kernel

private theorem box23069_11_gram21_run : box23069_11_gram19_right.bind (run row23069Orientation.signs 13 0x756265b2b25376a9b39895b676a487a964a9b9a892a7429792a6) = box23069_11_gram21_run0 :=
  box23069_11_gram21_run0_eq

private def box23069_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram21_run0 0 0 8 9 (110771720082587) false).map Grid.toRows)
private def box23069_11_gram21_left : Option (Grid 12) := box23069_11_gram21_leftRows.map Grid.ofRows
private theorem box23069_11_gram21_left_eq : splitChild? row23069Orientation.signs box23069_11_gram21_run0 0 0 8 9 (110771720082587) false = box23069_11_gram21_left := by decide +kernel

private def box23069_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram21_run0 0 0 8 9 (110771720082587) true).map Grid.toRows)
private def box23069_11_gram21_right : Option (Grid 12) := box23069_11_gram21_rightRows.map Grid.ofRows
private theorem box23069_11_gram21_right_eq : splitChild? row23069Orientation.signs box23069_11_gram21_run0 0 0 8 9 (110771720082587) true = box23069_11_gram21_right := by decide +kernel

private def box23069_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram21_left.bind (run row23069Orientation.signs 18 0x32a5a274a5b3a2735341423173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487))).map Grid.toRows)
private def box23069_11_gram22_run0 : Option (Grid 12) := box23069_11_gram22_run0Rows.map Grid.ofRows
private theorem box23069_11_gram22_run0_eq : (box23069_11_gram21_left.bind (run row23069Orientation.signs 18 0x32a5a274a5b3a2735341423173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487)) = box23069_11_gram22_run0 := by decide +kernel

private theorem box23069_11_gram22_run : box23069_11_gram21_left.bind (run row23069Orientation.signs 18 0x32a5a274a5b3a2735341423173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487) = box23069_11_gram22_run0 :=
  box23069_11_gram22_run0_eq

def box23069_11_gram22 : Tree 12 := .close 18 0x32a5a274a5b3a2735341423173a943a9b398a398549795b643bab4a9a3b8b9a8b398b487
private theorem box23069_11_gram22_checked : box23069_11_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram22_run (by decide +kernel)

private def box23069_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram21_right.bind (run row23069Orientation.signs 32 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9539895a7a597b487428792b682968795a5b3b2538253756284ba43ba82b9a3b8b39895a76597b48795b692b6a5b3b25387a986a9b4a9a3b8b9a8b398a5979583))).map Grid.toRows)
private def box23069_11_gram23_run0 : Option (Grid 12) := box23069_11_gram23_run0Rows.map Grid.ofRows
private theorem box23069_11_gram23_run0_eq : (box23069_11_gram21_right.bind (run row23069Orientation.signs 32 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9539895a7a597b487428792b682968795a5b3b2538253756284ba43ba82b9a3b8b39895a76597b48795b692b6a5b3b25387a986a9b4a9a3b8b9a8b398a5979583)) = box23069_11_gram23_run0 := by decide +kernel

private def box23069_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram23_run0.bind (run row23069Orientation.signs 32 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9))).map Grid.toRows)
private def box23069_11_gram23_run32 : Option (Grid 12) := box23069_11_gram23_run32Rows.map Grid.ofRows
private theorem box23069_11_gram23_run32_eq : (box23069_11_gram23_run0.bind (run row23069Orientation.signs 32 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9)) = box23069_11_gram23_run32 := by decide +kernel

private def box23069_11_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram23_run32.bind (run row23069Orientation.signs 5 0x43212130321043a9a398))).map Grid.toRows)
private def box23069_11_gram23_run64 : Option (Grid 12) := box23069_11_gram23_run64Rows.map Grid.ofRows
private theorem box23069_11_gram23_run64_eq : (box23069_11_gram23_run32.bind (run row23069Orientation.signs 5 0x43212130321043a9a398)) = box23069_11_gram23_run64 := by decide +kernel

private theorem box23069_11_gram23_run : box23069_11_gram21_right.bind (run row23069Orientation.signs 69 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9539895a7a597b487428792b682968795a5b3b2538253756284ba43ba82b9a3b8b39895a76597b48795b692b6a5b3b25387a986a9b4a9a3b8b9a8b398a5979583) = box23069_11_gram23_run64 :=
  run_from_eq row23069Orientation.signs 32 37 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9539895a7a597b487428792b682968795a5b3b2538253756284ba43ba82b9a3b8b39895a76597b48795b692b6a5b3b25387a986a9b4a9a3b8b9a8b398a5979583 box23069_11_gram23_run0_eq (run_from_eq row23069Orientation.signs 32 5 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9 box23069_11_gram23_run32_eq (box23069_11_gram23_run64_eq))

def box23069_11_gram23 : Tree 12 := .close 69 0x43212130321043a9a398428721878795a38581939583825391435341824143212130321085ba84ba5398a5975497b487428782968795719491842184a5b395838253423185ba84ba43a9539895a7a597b487428792b682968795a5b3b2538253756284ba43ba82b9a3b8b39895a76597b48795b692b6a5b3b25387a986a9b4a9a3b8b9a8b398a5979583
private theorem box23069_11_gram23_checked : box23069_11_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram23_run (by decide +kernel)

def box23069_11_gram21 : Tree 12 := .split 13 0x756265b2b25376a9b39895b676a487a964a9b9a892a7429792a6 8 9 (110771720082587) box23069_11_gram22 box23069_11_gram23
private theorem box23069_11_gram21_checked : box23069_11_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram21_run box23069_11_gram21_left_eq box23069_11_gram21_right_eq box23069_11_gram22_checked box23069_11_gram23_checked

def box23069_11_gram19 : Tree 12 := .split 5 0x65b2b253b398b9a89583 9 10 (72798033986974) box23069_11_gram20 box23069_11_gram21
private theorem box23069_11_gram19_checked : box23069_11_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram19_run box23069_11_gram19_left_eq box23069_11_gram19_right_eq box23069_11_gram20_checked box23069_11_gram21_checked

def box23069_11_gram15 : Tree 12 := .split 3 0x7690709474a9 8 9 (105637197648874) box23069_11_gram16 box23069_11_gram19
private theorem box23069_11_gram15_checked : box23069_11_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram15_run box23069_11_gram15_left_eq box23069_11_gram15_right_eq box23069_11_gram16_checked box23069_11_gram19_checked

private def box23069_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram14_right.bind (run row23069Orientation.signs 6 0x763274a963a9b9a892a792a6))).map Grid.toRows)
private def box23069_11_gram24_run0 : Option (Grid 12) := box23069_11_gram24_run0Rows.map Grid.ofRows
private theorem box23069_11_gram24_run0_eq : (box23069_11_gram14_right.bind (run row23069Orientation.signs 6 0x763274a963a9b9a892a792a6)) = box23069_11_gram24_run0 := by decide +kernel

private theorem box23069_11_gram24_run : box23069_11_gram14_right.bind (run row23069Orientation.signs 6 0x763274a963a9b9a892a792a6) = box23069_11_gram24_run0 :=
  box23069_11_gram24_run0_eq

private def box23069_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram24_run0 0 0 8 9 (105637197648874) false).map Grid.toRows)
private def box23069_11_gram24_left : Option (Grid 12) := box23069_11_gram24_leftRows.map Grid.ofRows
private theorem box23069_11_gram24_left_eq : splitChild? row23069Orientation.signs box23069_11_gram24_run0 0 0 8 9 (105637197648874) false = box23069_11_gram24_left := by decide +kernel

private def box23069_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram24_run0 0 0 8 9 (105637197648874) true).map Grid.toRows)
private def box23069_11_gram24_right : Option (Grid 12) := box23069_11_gram24_rightRows.map Grid.ofRows
private theorem box23069_11_gram24_right_eq : splitChild? row23069Orientation.signs box23069_11_gram24_run0 0 0 8 9 (105637197648874) true = box23069_11_gram24_right := by decide +kernel

private def box23069_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram24_left.bind (run row23069Orientation.signs 5 0x825382b9b253b398b9a8))).map Grid.toRows)
private def box23069_11_gram25_run0 : Option (Grid 12) := box23069_11_gram25_run0Rows.map Grid.ofRows
private theorem box23069_11_gram25_run0_eq : (box23069_11_gram24_left.bind (run row23069Orientation.signs 5 0x825382b9b253b398b9a8)) = box23069_11_gram25_run0 := by decide +kernel

private theorem box23069_11_gram25_run : box23069_11_gram24_left.bind (run row23069Orientation.signs 5 0x825382b9b253b398b9a8) = box23069_11_gram25_run0 :=
  box23069_11_gram25_run0_eq

private def box23069_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram25_run0 0 0 9 10 (89966698800323) false).map Grid.toRows)
private def box23069_11_gram25_left : Option (Grid 12) := box23069_11_gram25_leftRows.map Grid.ofRows
private theorem box23069_11_gram25_left_eq : splitChild? row23069Orientation.signs box23069_11_gram25_run0 0 0 9 10 (89966698800323) false = box23069_11_gram25_left := by decide +kernel

private def box23069_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram25_run0 0 0 9 10 (89966698800323) true).map Grid.toRows)
private def box23069_11_gram25_right : Option (Grid 12) := box23069_11_gram25_rightRows.map Grid.ofRows
private theorem box23069_11_gram25_right_eq : splitChild? row23069Orientation.signs box23069_11_gram25_run0 0 0 9 10 (89966698800323) true = box23069_11_gram25_right := by decide +kernel

private def box23069_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram25_left.bind (run row23069Orientation.signs 11 0x43baa3b8b3984297b48787a976a9b4a974a964a9b9a8))).map Grid.toRows)
private def box23069_11_gram26_run0 : Option (Grid 12) := box23069_11_gram26_run0Rows.map Grid.ofRows
private theorem box23069_11_gram26_run0_eq : (box23069_11_gram25_left.bind (run row23069Orientation.signs 11 0x43baa3b8b3984297b48787a976a9b4a974a964a9b9a8)) = box23069_11_gram26_run0 := by decide +kernel

private theorem box23069_11_gram26_run : box23069_11_gram25_left.bind (run row23069Orientation.signs 11 0x43baa3b8b3984297b48787a976a9b4a974a964a9b9a8) = box23069_11_gram26_run0 :=
  box23069_11_gram26_run0_eq

private def box23069_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram26_run0 0 0 8 9 (100502675215161) false).map Grid.toRows)
private def box23069_11_gram26_left : Option (Grid 12) := box23069_11_gram26_leftRows.map Grid.ofRows
private theorem box23069_11_gram26_left_eq : splitChild? row23069Orientation.signs box23069_11_gram26_run0 0 0 8 9 (100502675215161) false = box23069_11_gram26_left := by decide +kernel

private def box23069_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram26_run0 0 0 8 9 (100502675215161) true).map Grid.toRows)
private def box23069_11_gram26_right : Option (Grid 12) := box23069_11_gram26_rightRows.map Grid.ofRows
private theorem box23069_11_gram26_right_eq : splitChild? row23069Orientation.signs box23069_11_gram26_run0 0 0 8 9 (100502675215161) true = box23069_11_gram26_right := by decide +kernel

private def box23069_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram26_left.bind (run row23069Orientation.signs 7 0x9764647274627642423143a9a398))).map Grid.toRows)
private def box23069_11_gram27_run0 : Option (Grid 12) := box23069_11_gram27_run0Rows.map Grid.ofRows
private theorem box23069_11_gram27_run0_eq : (box23069_11_gram26_left.bind (run row23069Orientation.signs 7 0x9764647274627642423143a9a398)) = box23069_11_gram27_run0 := by decide +kernel

private theorem box23069_11_gram27_run : box23069_11_gram26_left.bind (run row23069Orientation.signs 7 0x9764647274627642423143a9a398) = box23069_11_gram27_run0 :=
  box23069_11_gram27_run0_eq

def box23069_11_gram27 : Tree 12 := .close 7 0x9764647274627642423143a9a398
private theorem box23069_11_gram27_checked : box23069_11_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram27_run (by decide +kernel)

private def box23069_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram26_right.bind (run row23069Orientation.signs 11 0x60746472607276424231403143a9a39843baa3b8b398))).map Grid.toRows)
private def box23069_11_gram28_run0 : Option (Grid 12) := box23069_11_gram28_run0Rows.map Grid.ofRows
private theorem box23069_11_gram28_run0_eq : (box23069_11_gram26_right.bind (run row23069Orientation.signs 11 0x60746472607276424231403143a9a39843baa3b8b398)) = box23069_11_gram28_run0 := by decide +kernel

private theorem box23069_11_gram28_run : box23069_11_gram26_right.bind (run row23069Orientation.signs 11 0x60746472607276424231403143a9a39843baa3b8b398) = box23069_11_gram28_run0 :=
  box23069_11_gram28_run0_eq

def box23069_11_gram28 : Tree 12 := .close 11 0x60746472607276424231403143a9a39843baa3b8b398
private theorem box23069_11_gram28_checked : box23069_11_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram28_run (by decide +kernel)

def box23069_11_gram26 : Tree 12 := .split 11 0x43baa3b8b3984297b48787a976a9b4a974a964a9b9a8 8 9 (100502675215161) box23069_11_gram27 box23069_11_gram28
private theorem box23069_11_gram26_checked : box23069_11_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram26_run box23069_11_gram26_left_eq box23069_11_gram26_right_eq box23069_11_gram27_checked box23069_11_gram28_checked

private def box23069_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram25_right.bind (run row23069Orientation.signs 32 0x84323271824132414231432121307120321084ba4398429792b67194709491842184b473b25391434382428182414031432184ba43bab4a973a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6))).map Grid.toRows)
private def box23069_11_gram29_run0 : Option (Grid 12) := box23069_11_gram29_run0Rows.map Grid.ofRows
private theorem box23069_11_gram29_run0_eq : (box23069_11_gram25_right.bind (run row23069Orientation.signs 32 0x84323271824132414231432121307120321084ba4398429792b67194709491842184b473b25391434382428182414031432184ba43bab4a973a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6)) = box23069_11_gram29_run0 := by decide +kernel

private def box23069_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram29_run0.bind (run row23069Orientation.signs 9 0x843232718241324142314321213071203210))).map Grid.toRows)
private def box23069_11_gram29_run32 : Option (Grid 12) := box23069_11_gram29_run32Rows.map Grid.ofRows
private theorem box23069_11_gram29_run32_eq : (box23069_11_gram29_run0.bind (run row23069Orientation.signs 9 0x843232718241324142314321213071203210)) = box23069_11_gram29_run32 := by decide +kernel

private theorem box23069_11_gram29_run : box23069_11_gram25_right.bind (run row23069Orientation.signs 41 0x84323271824132414231432121307120321084ba4398429792b67194709491842184b473b25391434382428182414031432184ba43bab4a973a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6) = box23069_11_gram29_run32 :=
  run_from_eq row23069Orientation.signs 32 9 0x84323271824132414231432121307120321084ba4398429792b67194709491842184b473b25391434382428182414031432184ba43bab4a973a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6 box23069_11_gram29_run0_eq (box23069_11_gram29_run32_eq)

def box23069_11_gram29 : Tree 12 := .close 41 0x84323271824132414231432121307120321084ba4398429792b67194709491842184b473b25391434382428182414031432184ba43bab4a973a9a3b8b3984297b487829687a986a974a943a9b9a892a792a6
private theorem box23069_11_gram29_checked : box23069_11_gram29.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram29_run (by decide +kernel)

def box23069_11_gram25 : Tree 12 := .split 5 0x825382b9b253b398b9a8 9 10 (89966698800323) box23069_11_gram26 box23069_11_gram29
private theorem box23069_11_gram25_checked : box23069_11_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram25_run box23069_11_gram25_left_eq box23069_11_gram25_right_eq box23069_11_gram26_checked box23069_11_gram29_checked

private def box23069_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram24_right.bind (run row23069Orientation.signs 23 0xa5b3a385a5b3a385a5b3a597829665b2956292b6b25365b2a3b982b9b398b487b25387a986a9b9a8a598b3989583))).map Grid.toRows)
private def box23069_11_gram30_run0 : Option (Grid 12) := box23069_11_gram30_run0Rows.map Grid.ofRows
private theorem box23069_11_gram30_run0_eq : (box23069_11_gram24_right.bind (run row23069Orientation.signs 23 0xa5b3a385a5b3a385a5b3a597829665b2956292b6b25365b2a3b982b9b398b487b25387a986a9b9a8a598b3989583)) = box23069_11_gram30_run0 := by decide +kernel

private theorem box23069_11_gram30_run : box23069_11_gram24_right.bind (run row23069Orientation.signs 23 0xa5b3a385a5b3a385a5b3a597829665b2956292b6b25365b2a3b982b9b398b487b25387a986a9b9a8a598b3989583) = box23069_11_gram30_run0 :=
  box23069_11_gram30_run0_eq

private def box23069_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram30_run0 0 0 9 10 (89966698800323) false).map Grid.toRows)
private def box23069_11_gram30_left : Option (Grid 12) := box23069_11_gram30_leftRows.map Grid.ofRows
private theorem box23069_11_gram30_left_eq : splitChild? row23069Orientation.signs box23069_11_gram30_run0 0 0 9 10 (89966698800323) false = box23069_11_gram30_left := by decide +kernel

private def box23069_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_11_gram30_run0 0 0 9 10 (89966698800323) true).map Grid.toRows)
private def box23069_11_gram30_right : Option (Grid 12) := box23069_11_gram30_rightRows.map Grid.ofRows
private theorem box23069_11_gram30_right_eq : splitChild? row23069Orientation.signs box23069_11_gram30_run0 0 0 9 10 (89966698800323) true = box23069_11_gram30_right := by decide +kernel

private def box23069_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram30_left.bind (run row23069Orientation.signs 32 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba539895a7a597b48754874287a3b5879591842184a5b3958382532130321085ba84baa597b4878795a3852184825395a7a5974297756284ba87a976a9b4a974a943a9))).map Grid.toRows)
private def box23069_11_gram31_run0 : Option (Grid 12) := box23069_11_gram31_run0Rows.map Grid.ofRows
private theorem box23069_11_gram31_run0_eq : (box23069_11_gram30_left.bind (run row23069Orientation.signs 32 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba539895a7a597b48754874287a3b5879591842184a5b3958382532130321085ba84baa597b4878795a3852184825395a7a5974297756284ba87a976a9b4a974a943a9)) = box23069_11_gram31_run0 := by decide +kernel

private def box23069_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram31_run0.bind (run row23069Orientation.signs 32 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba5398))).map Grid.toRows)
private def box23069_11_gram31_run32 : Option (Grid 12) := box23069_11_gram31_run32Rows.map Grid.ofRows
private theorem box23069_11_gram31_run32_eq : (box23069_11_gram31_run0.bind (run row23069Orientation.signs 32 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba5398)) = box23069_11_gram31_run32 := by decide +kernel

private def box23069_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram31_run32.bind (run row23069Orientation.signs 8 0x54325481534132414231542143212130))).map Grid.toRows)
private def box23069_11_gram31_run64 : Option (Grid 12) := box23069_11_gram31_run64Rows.map Grid.ofRows
private theorem box23069_11_gram31_run64_eq : (box23069_11_gram31_run32.bind (run row23069Orientation.signs 8 0x54325481534132414231542143212130)) = box23069_11_gram31_run64 := by decide +kernel

private theorem box23069_11_gram31_run : box23069_11_gram30_left.bind (run row23069Orientation.signs 72 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba539895a7a597b48754874287a3b5879591842184a5b3958382532130321085ba84baa597b4878795a3852184825395a7a5974297756284ba87a976a9b4a974a943a9) = box23069_11_gram31_run64 :=
  run_from_eq row23069Orientation.signs 32 40 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba539895a7a597b48754874287a3b5879591842184a5b3958382532130321085ba84baa597b4878795a3852184825395a7a5974297756284ba87a976a9b4a974a943a9 box23069_11_gram31_run0_eq (run_from_eq row23069Orientation.signs 32 8 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba5398 box23069_11_gram31_run32_eq (box23069_11_gram31_run64_eq))

def box23069_11_gram31 : Tree 12 := .close 72 0x54325481534132414231542143212130321085ba84ba81ba43a9b1a8539895a7a597b4874287a3b5b4a5b1a58795a185a1942184a5b3819395838253914343825481428143212130321085ba84ba539895a7a597b48754874287a3b5879591842184a5b3958382532130321085ba84baa597b4878795a3852184825395a7a5974297756284ba87a976a9b4a974a943a9
private theorem box23069_11_gram31_checked : box23069_11_gram31.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box23069_11_gram31_run (by decide +kernel)

private def box23069_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram30_right.bind (run row23069Orientation.signs 5 0x82ba82a9a29792b6b9a8))).map Grid.toRows)
private def box23069_11_gram32_run0 : Option (Grid 12) := box23069_11_gram32_run0Rows.map Grid.ofRows
private theorem box23069_11_gram32_run0_eq : (box23069_11_gram30_right.bind (run row23069Orientation.signs 5 0x82ba82a9a29792b6b9a8)) = box23069_11_gram32_run0 := by decide +kernel

private theorem box23069_11_gram32_run : box23069_11_gram30_right.bind (run row23069Orientation.signs 5 0x82ba82a9a29792b6b9a8) = box23069_11_gram32_run0 :=
  box23069_11_gram32_run0_eq

def box23069_11_gram32 : Tree 12 := .close 5 0x82ba82a9a29792b6b9a8
private theorem box23069_11_gram32_checked : box23069_11_gram32.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram32_run (by decide +kernel)

def box23069_11_gram30 : Tree 12 := .split 23 0xa5b3a385a5b3a385a5b3a597829665b2956292b6b25365b2a3b982b9b398b487b25387a986a9b9a8a598b3989583 9 10 (89966698800323) box23069_11_gram31 box23069_11_gram32
private theorem box23069_11_gram30_checked : box23069_11_gram30.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram30_run box23069_11_gram30_left_eq box23069_11_gram30_right_eq box23069_11_gram31_checked box23069_11_gram32_checked

def box23069_11_gram24 : Tree 12 := .split 6 0x763274a963a9b9a892a792a6 8 9 (105637197648874) box23069_11_gram25 box23069_11_gram30
private theorem box23069_11_gram24_checked : box23069_11_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram24_run box23069_11_gram24_left_eq box23069_11_gram24_right_eq box23069_11_gram25_checked box23069_11_gram30_checked

def box23069_11_gram14 : Tree 12 := .split 0 0x0 9 10 (81382366393649) box23069_11_gram15 box23069_11_gram24
private theorem box23069_11_gram14_checked : box23069_11_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram14_run box23069_11_gram14_left_eq box23069_11_gram14_right_eq box23069_11_gram15_checked box23069_11_gram24_checked

def box23069_11_gram6 : Tree 12 := .split 1 0x92a7 8 9 (95368152781448) box23069_11_gram7 box23069_11_gram14
private theorem box23069_11_gram6_checked : box23069_11_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram6_run box23069_11_gram6_left_eq box23069_11_gram6_right_eq box23069_11_gram7_checked box23069_11_gram14_checked

def box23069_11_gram4 : Tree 12 := .split 0 0x0 9 10 (64213701580300) box23069_11_gram5 box23069_11_gram6
private theorem box23069_11_gram4_checked : box23069_11_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_11_gram4_run box23069_11_gram4_left_eq box23069_11_gram4_right_eq box23069_11_gram5_checked box23069_11_gram6_checked

def box23069_11_gram2 : Tree 12 := .split 0 0x0 8 9 (74830063046596) box23069_11_gram3 box23069_11_gram4
private theorem box23069_11_gram2_checked : box23069_11_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram2_run box23069_11_gram2_left_eq box23069_11_gram2_right_eq box23069_11_gram3_checked box23069_11_gram4_checked

private def box23069_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram1_right.bind (run row23069Orientation.signs 32 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6a094a273a072703232a0a690a320b3a9a3b8b3a890a7a29792a6a27370a2a072703232a0a960a320b3a9a29792a6a273a372a072a690a320a29792a6a194a094))).map Grid.toRows)
private def box23069_11_gram33_run0 : Option (Grid 12) := box23069_11_gram33_run0Rows.map Grid.ofRows
private theorem box23069_11_gram33_run0_eq : (box23069_11_gram1_right.bind (run row23069Orientation.signs 32 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6a094a273a072703232a0a690a320b3a9a3b8b3a890a7a29792a6a27370a2a072703232a0a960a320b3a9a29792a6a273a372a072a690a320a29792a6a194a094)) = box23069_11_gram33_run0 := by decide +kernel

private def box23069_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram33_run0.bind (run row23069Orientation.signs 32 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6))).map Grid.toRows)
private def box23069_11_gram33_run32 : Option (Grid 12) := box23069_11_gram33_run32Rows.map Grid.ofRows
private theorem box23069_11_gram33_run32_eq : (box23069_11_gram33_run0.bind (run row23069Orientation.signs 32 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6)) = box23069_11_gram33_run32 := by decide +kernel

private def box23069_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram33_run32.bind (run row23069Orientation.signs 32 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a960))).map Grid.toRows)
private def box23069_11_gram33_run64 : Option (Grid 12) := box23069_11_gram33_run64Rows.map Grid.ofRows
private theorem box23069_11_gram33_run64_eq : (box23069_11_gram33_run32.bind (run row23069Orientation.signs 32 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a960)) = box23069_11_gram33_run64 := by decide +kernel

private def box23069_11_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_11_gram33_run64.bind (run row23069Orientation.signs 10 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b1939143))).map Grid.toRows)
private def box23069_11_gram33_run96 : Option (Grid 12) := box23069_11_gram33_run96Rows.map Grid.ofRows
private theorem box23069_11_gram33_run96_eq : (box23069_11_gram33_run64.bind (run row23069Orientation.signs 10 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b1939143)) = box23069_11_gram33_run96 := by decide +kernel

private theorem box23069_11_gram33_run : box23069_11_gram1_right.bind (run row23069Orientation.signs 106 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6a094a273a072703232a0a690a320b3a9a3b8b3a890a7a29792a6a27370a2a072703232a0a960a320b3a9a29792a6a273a372a072a690a320a29792a6a194a094) = box23069_11_gram33_run96 :=
  run_from_eq row23069Orientation.signs 32 74 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6a094a273a072703232a0a690a320b3a9a3b8b3a890a7a29792a6a27370a2a072703232a0a960a320b3a9a29792a6a273a372a072a690a320a29792a6a194a094 box23069_11_gram33_run0_eq (run_from_eq row23069Orientation.signs 32 42 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6 box23069_11_gram33_run32_eq (run_from_eq row23069Orientation.signs 32 10 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a960 box23069_11_gram33_run64_eq (box23069_11_gram33_run96_eq)))

def box23069_11_gram33 : Tree 12 := .close 106 0x81baa1b8b1a8a1b5b1a581a5a194a5b3b19391434382a532a13282a14281432182a032a02130a320b3a943a9a3b8b3a8a297429792a691a4a194a0942184b9a3a273825391a2a072a132703282a032a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a297429792a642a6a194a094a273215391a2a072703232a0a690a9602130a32074a9b3a9a3b8b3a892a790a7a29792a6a094a273a072703232a0a690a320b3a9a3b8b3a890a7a29792a6a27370a2a072703232a0a960a320b3a9a29792a6a273a372a072a690a320a29792a6a194a094
private theorem box23069_11_gram33_checked : box23069_11_gram33.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_11_gram33_run (by decide +kernel)

def box23069_11_gram1 : Tree 12 := .split 23 0x21303210215370323210213032102153213032102153213032102153213032102153213032109183215321303210 9 10 (98551031206998) box23069_11_gram2 box23069_11_gram33
theorem box23069_11_gram1_checked : box23069_11_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_11_gram1_run box23069_11_gram1_left_eq box23069_11_gram1_right_eq box23069_11_gram2_checked box23069_11_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
