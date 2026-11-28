module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.Bounds

/-! # Gram checks for row 11394 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11394_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram0_right.bind (run row11394Orientation.signs 1 0x2130))).map Grid.toRows)
private def box11394_15_gram6_run0 : Option (Grid 12) := box11394_15_gram6_run0Rows.map Grid.ofRows
private theorem box11394_15_gram6_run0_eq : (box11394_15_gram0_right.bind (run row11394Orientation.signs 1 0x2130)) = box11394_15_gram6_run0 := by decide +kernel

private theorem box11394_15_gram6_run : box11394_15_gram0_right.bind (run row11394Orientation.signs 1 0x2130) = box11394_15_gram6_run0 :=
  box11394_15_gram6_run0_eq

private def box11394_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram6_run0 0 0 5 10 (97948852308881) false).map Grid.toRows)
private def box11394_15_gram6_left : Option (Grid 12) := box11394_15_gram6_leftRows.map Grid.ofRows
private theorem box11394_15_gram6_left_eq : splitChild? row11394Orientation.signs box11394_15_gram6_run0 0 0 5 10 (97948852308881) false = box11394_15_gram6_left := by decide +kernel

private def box11394_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram6_run0 0 0 5 10 (97948852308881) true).map Grid.toRows)
private def box11394_15_gram6_right : Option (Grid 12) := box11394_15_gram6_rightRows.map Grid.ofRows
private theorem box11394_15_gram6_right_eq : splitChild? row11394Orientation.signs box11394_15_gram6_run0 0 0 5 10 (97948852308881) true = box11394_15_gram6_right := by decide +kernel

private theorem box11394_15_gram7_run : box11394_15_gram6_left.bind (run row11394Orientation.signs 0 0x0) = box11394_15_gram6_left :=
  run_from_zero row11394Orientation.signs 0 box11394_15_gram6_left

private def box11394_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram6_left 0 0 5 11 (-64068268806423) false).map Grid.toRows)
private def box11394_15_gram7_left : Option (Grid 12) := box11394_15_gram7_leftRows.map Grid.ofRows
private theorem box11394_15_gram7_left_eq : splitChild? row11394Orientation.signs box11394_15_gram6_left 0 0 5 11 (-64068268806423) false = box11394_15_gram7_left := by decide +kernel

private def box11394_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram6_left 0 0 5 11 (-64068268806423) true).map Grid.toRows)
private def box11394_15_gram7_right : Option (Grid 12) := box11394_15_gram7_rightRows.map Grid.ofRows
private theorem box11394_15_gram7_right_eq : splitChild? row11394Orientation.signs box11394_15_gram6_left 0 0 5 11 (-64068268806423) true = box11394_15_gram7_right := by decide +kernel

private theorem box11394_15_gram8_run : box11394_15_gram7_left.bind (run row11394Orientation.signs 0 0x0) = box11394_15_gram7_left :=
  run_from_zero row11394Orientation.signs 0 box11394_15_gram7_left

private def box11394_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram7_left 0 0 5 10 (63912612131241) false).map Grid.toRows)
private def box11394_15_gram8_left : Option (Grid 12) := box11394_15_gram8_leftRows.map Grid.ofRows
private theorem box11394_15_gram8_left_eq : splitChild? row11394Orientation.signs box11394_15_gram7_left 0 0 5 10 (63912612131241) false = box11394_15_gram8_left := by decide +kernel

private def box11394_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram7_left 0 0 5 10 (63912612131241) true).map Grid.toRows)
private def box11394_15_gram8_right : Option (Grid 12) := box11394_15_gram8_rightRows.map Grid.ofRows
private theorem box11394_15_gram8_right_eq : splitChild? row11394Orientation.signs box11394_15_gram7_left 0 0 5 10 (63912612131241) true = box11394_15_gram8_right := by decide +kernel

private theorem box11394_15_gram9_run : box11394_15_gram8_left.bind (run row11394Orientation.signs 0 0x0) = box11394_15_gram8_left :=
  run_from_zero row11394Orientation.signs 0 box11394_15_gram8_left

private def box11394_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram8_left 0 0 5 11 (-81164217232834) false).map Grid.toRows)
private def box11394_15_gram9_left : Option (Grid 12) := box11394_15_gram9_leftRows.map Grid.ofRows
private theorem box11394_15_gram9_left_eq : splitChild? row11394Orientation.signs box11394_15_gram8_left 0 0 5 11 (-81164217232834) false = box11394_15_gram9_left := by decide +kernel

private def box11394_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram8_left 0 0 5 11 (-81164217232834) true).map Grid.toRows)
private def box11394_15_gram9_right : Option (Grid 12) := box11394_15_gram9_rightRows.map Grid.ofRows
private theorem box11394_15_gram9_right_eq : splitChild? row11394Orientation.signs box11394_15_gram8_left 0 0 5 11 (-81164217232834) true = box11394_15_gram9_right := by decide +kernel

private theorem box11394_15_gram10_run : box11394_15_gram9_left.bind (run row11394Orientation.signs 0 0x0) = box11394_15_gram9_left :=
  run_from_zero row11394Orientation.signs 0 box11394_15_gram9_left

private def box11394_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram9_left 0 0 5 10 (46894492042421) false).map Grid.toRows)
private def box11394_15_gram10_left : Option (Grid 12) := box11394_15_gram10_leftRows.map Grid.ofRows
private theorem box11394_15_gram10_left_eq : splitChild? row11394Orientation.signs box11394_15_gram9_left 0 0 5 10 (46894492042421) false = box11394_15_gram10_left := by decide +kernel

private def box11394_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram9_left 0 0 5 10 (46894492042421) true).map Grid.toRows)
private def box11394_15_gram10_right : Option (Grid 12) := box11394_15_gram10_rightRows.map Grid.ofRows
private theorem box11394_15_gram10_right_eq : splitChild? row11394Orientation.signs box11394_15_gram9_left 0 0 5 10 (46894492042421) true = box11394_15_gram10_right := by decide +kernel

private def box11394_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram10_left.bind (run row11394Orientation.signs 17 0xa2b9b2a9b296a296928698a586a5b285a26592548273425395ba65ba53a887a582a5))).map Grid.toRows)
private def box11394_15_gram11_run0 : Option (Grid 12) := box11394_15_gram11_run0Rows.map Grid.ofRows
private theorem box11394_15_gram11_run0_eq : (box11394_15_gram10_left.bind (run row11394Orientation.signs 17 0xa2b9b2a9b296a296928698a586a5b285a26592548273425395ba65ba53a887a582a5)) = box11394_15_gram11_run0 := by decide +kernel

private theorem box11394_15_gram11_run : box11394_15_gram10_left.bind (run row11394Orientation.signs 17 0xa2b9b2a9b296a296928698a586a5b285a26592548273425395ba65ba53a887a582a5) = box11394_15_gram11_run0 :=
  box11394_15_gram11_run0_eq

def box11394_15_gram11 : Tree 12 := .close 17 0xa2b9b2a9b296a296928698a586a5b285a26592548273425395ba65ba53a887a582a5
private theorem box11394_15_gram11_checked : box11394_15_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram11_run (by decide +kernel)

private def box11394_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram10_right.bind (run row11394Orientation.signs 23 0xa2b6b285827332412130324121303241213032412130a4756475324174b587a5b4959254425395ba65ba53b8b8a5))).map Grid.toRows)
private def box11394_15_gram12_run0 : Option (Grid 12) := box11394_15_gram12_run0Rows.map Grid.ofRows
private theorem box11394_15_gram12_run0_eq : (box11394_15_gram10_right.bind (run row11394Orientation.signs 23 0xa2b6b285827332412130324121303241213032412130a4756475324174b587a5b4959254425395ba65ba53b8b8a5)) = box11394_15_gram12_run0 := by decide +kernel

private theorem box11394_15_gram12_run : box11394_15_gram10_right.bind (run row11394Orientation.signs 23 0xa2b6b285827332412130324121303241213032412130a4756475324174b587a5b4959254425395ba65ba53b8b8a5) = box11394_15_gram12_run0 :=
  box11394_15_gram12_run0_eq

private def box11394_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram12_run0 0 0 5 11 (-89712191446039) false).map Grid.toRows)
private def box11394_15_gram12_left : Option (Grid 12) := box11394_15_gram12_leftRows.map Grid.ofRows
private theorem box11394_15_gram12_left_eq : splitChild? row11394Orientation.signs box11394_15_gram12_run0 0 0 5 11 (-89712191446039) false = box11394_15_gram12_left := by decide +kernel

private def box11394_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram12_run0 0 0 5 11 (-89712191446039) true).map Grid.toRows)
private def box11394_15_gram12_right : Option (Grid 12) := box11394_15_gram12_rightRows.map Grid.ofRows
private theorem box11394_15_gram12_right_eq : splitChild? row11394Orientation.signs box11394_15_gram12_run0 0 0 5 11 (-89712191446039) true = box11394_15_gram12_right := by decide +kernel

private def box11394_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram12_left.bind (run row11394Orientation.signs 17 0x965465929562645295ba65ba64ba92ba42a7a2b6b2a6a7b5a4b574b5a2b5b4a5b495))).map Grid.toRows)
private def box11394_15_gram13_run0 : Option (Grid 12) := box11394_15_gram13_run0Rows.map Grid.ofRows
private theorem box11394_15_gram13_run0_eq : (box11394_15_gram12_left.bind (run row11394Orientation.signs 17 0x965465929562645295ba65ba64ba92ba42a7a2b6b2a6a7b5a4b574b5a2b5b4a5b495)) = box11394_15_gram13_run0 := by decide +kernel

private theorem box11394_15_gram13_run : box11394_15_gram12_left.bind (run row11394Orientation.signs 17 0x965465929562645295ba65ba64ba92ba42a7a2b6b2a6a7b5a4b574b5a2b5b4a5b495) = box11394_15_gram13_run0 :=
  box11394_15_gram13_run0_eq

def box11394_15_gram13 : Tree 12 := .close 17 0x965465929562645295ba65ba64ba92ba42a7a2b6b2a6a7b5a4b574b5a2b5b4a5b495
private theorem box11394_15_gram13_checked : box11394_15_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram13_run (by decide +kernel)

private def box11394_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram12_right.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a7a7b597b576b574b5b495))).map Grid.toRows)
private def box11394_15_gram14_run0 : Option (Grid 12) := box11394_15_gram14_run0Rows.map Grid.ofRows
private theorem box11394_15_gram14_run0_eq : (box11394_15_gram12_right.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a7a7b597b576b574b5b495)) = box11394_15_gram14_run0 := by decide +kernel

private theorem box11394_15_gram14_run : box11394_15_gram12_right.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a7a7b597b576b574b5b495) = box11394_15_gram14_run0 :=
  box11394_15_gram14_run0_eq

def box11394_15_gram14 : Tree 12 := .close 14 0x7065769465949564645295ba65ba64ba64a7a7b597b576b574b5b495
private theorem box11394_15_gram14_checked : box11394_15_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram14_run (by decide +kernel)

def box11394_15_gram12 : Tree 12 := .split 23 0xa2b6b285827332412130324121303241213032412130a4756475324174b587a5b4959254425395ba65ba53b8b8a5 5 11 (-89712191446039) box11394_15_gram13 box11394_15_gram14
private theorem box11394_15_gram12_checked : box11394_15_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram12_run box11394_15_gram12_left_eq box11394_15_gram12_right_eq box11394_15_gram13_checked box11394_15_gram14_checked

def box11394_15_gram10 : Tree 12 := .split 0 0x0 5 10 (46894492042421) box11394_15_gram11 box11394_15_gram12
private theorem box11394_15_gram10_checked : box11394_15_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram10_run box11394_15_gram10_left_eq box11394_15_gram10_right_eq box11394_15_gram11_checked box11394_15_gram12_checked

private theorem box11394_15_gram15_run : box11394_15_gram9_right.bind (run row11394Orientation.signs 0 0x0) = box11394_15_gram9_right :=
  run_from_zero row11394Orientation.signs 0 box11394_15_gram9_right

private def box11394_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram9_right 0 0 5 10 (46894492042421) false).map Grid.toRows)
private def box11394_15_gram15_left : Option (Grid 12) := box11394_15_gram15_leftRows.map Grid.ofRows
private theorem box11394_15_gram15_left_eq : splitChild? row11394Orientation.signs box11394_15_gram9_right 0 0 5 10 (46894492042421) false = box11394_15_gram15_left := by decide +kernel

private def box11394_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram9_right 0 0 5 10 (46894492042421) true).map Grid.toRows)
private def box11394_15_gram15_right : Option (Grid 12) := box11394_15_gram15_rightRows.map Grid.ofRows
private theorem box11394_15_gram15_right_eq : splitChild? row11394Orientation.signs box11394_15_gram9_right 0 0 5 10 (46894492042421) true = box11394_15_gram15_right := by decide +kernel

private def box11394_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram15_left.bind (run row11394Orientation.signs 13 0x32a8a2968296928698a586a5a2659254425395ba65ba53a882a5))).map Grid.toRows)
private def box11394_15_gram16_run0 : Option (Grid 12) := box11394_15_gram16_run0Rows.map Grid.ofRows
private theorem box11394_15_gram16_run0_eq : (box11394_15_gram15_left.bind (run row11394Orientation.signs 13 0x32a8a2968296928698a586a5a2659254425395ba65ba53a882a5)) = box11394_15_gram16_run0 := by decide +kernel

private theorem box11394_15_gram16_run : box11394_15_gram15_left.bind (run row11394Orientation.signs 13 0x32a8a2968296928698a586a5a2659254425395ba65ba53a882a5) = box11394_15_gram16_run0 :=
  box11394_15_gram16_run0_eq

def box11394_15_gram16 : Tree 12 := .close 13 0x32a8a2968296928698a586a5a2659254425395ba65ba53a882a5
private theorem box11394_15_gram16_checked : box11394_15_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram16_run (by decide +kernel)

private def box11394_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram15_right.bind (run row11394Orientation.signs 29 0x7065769497a2769265929562645264ba92ba42a7b2a6a296928697b5a4b574b564b598a586a592a582a5b495a2659254425395ba65ba53b8a7b5))).map Grid.toRows)
private def box11394_15_gram17_run0 : Option (Grid 12) := box11394_15_gram17_run0Rows.map Grid.ofRows
private theorem box11394_15_gram17_run0_eq : (box11394_15_gram15_right.bind (run row11394Orientation.signs 29 0x7065769497a2769265929562645264ba92ba42a7b2a6a296928697b5a4b574b564b598a586a592a582a5b495a2659254425395ba65ba53b8a7b5)) = box11394_15_gram17_run0 := by decide +kernel

private theorem box11394_15_gram17_run : box11394_15_gram15_right.bind (run row11394Orientation.signs 29 0x7065769497a2769265929562645264ba92ba42a7b2a6a296928697b5a4b574b564b598a586a592a582a5b495a2659254425395ba65ba53b8a7b5) = box11394_15_gram17_run0 :=
  box11394_15_gram17_run0_eq

def box11394_15_gram17 : Tree 12 := .close 29 0x7065769497a2769265929562645264ba92ba42a7b2a6a296928697b5a4b574b564b598a586a592a582a5b495a2659254425395ba65ba53b8a7b5
private theorem box11394_15_gram17_checked : box11394_15_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram17_run (by decide +kernel)

def box11394_15_gram15 : Tree 12 := .split 0 0x0 5 10 (46894492042421) box11394_15_gram16 box11394_15_gram17
private theorem box11394_15_gram15_checked : box11394_15_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram15_run box11394_15_gram15_left_eq box11394_15_gram15_right_eq box11394_15_gram16_checked box11394_15_gram17_checked

def box11394_15_gram9 : Tree 12 := .split 0 0x0 5 11 (-81164217232834) box11394_15_gram10 box11394_15_gram15
private theorem box11394_15_gram9_checked : box11394_15_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram9_run box11394_15_gram9_left_eq box11394_15_gram9_right_eq box11394_15_gram10_checked box11394_15_gram15_checked

private def box11394_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram8_right.bind (run row11394Orientation.signs 11 0x327021307032327070323270708187a574a570323270))).map Grid.toRows)
private def box11394_15_gram18_run0 : Option (Grid 12) := box11394_15_gram18_run0Rows.map Grid.ofRows
private theorem box11394_15_gram18_run0_eq : (box11394_15_gram8_right.bind (run row11394Orientation.signs 11 0x327021307032327070323270708187a574a570323270)) = box11394_15_gram18_run0 := by decide +kernel

private theorem box11394_15_gram18_run : box11394_15_gram8_right.bind (run row11394Orientation.signs 11 0x327021307032327070323270708187a574a570323270) = box11394_15_gram18_run0 :=
  box11394_15_gram18_run0_eq

private def box11394_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram18_run0 0 0 5 11 (-81164217232834) false).map Grid.toRows)
private def box11394_15_gram18_left : Option (Grid 12) := box11394_15_gram18_leftRows.map Grid.ofRows
private theorem box11394_15_gram18_left_eq : splitChild? row11394Orientation.signs box11394_15_gram18_run0 0 0 5 11 (-81164217232834) false = box11394_15_gram18_left := by decide +kernel

private def box11394_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram18_run0 0 0 5 11 (-81164217232834) true).map Grid.toRows)
private def box11394_15_gram18_right : Option (Grid 12) := box11394_15_gram18_rightRows.map Grid.ofRows
private theorem box11394_15_gram18_right_eq : splitChild? row11394Orientation.signs box11394_15_gram18_run0 0 0 5 11 (-81164217232834) true = box11394_15_gram18_right := by decide +kernel

private def box11394_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram18_left.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b58143703232414031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b1548143b17240314320a4b9b4a942a751a7a2b6b2a687b574b5b1a5a172a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_15_gram19_run0 : Option (Grid 12) := box11394_15_gram19_run0Rows.map Grid.ofRows
private theorem box11394_15_gram19_run0_eq : (box11394_15_gram18_left.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b58143703232414031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b1548143b17240314320a4b9b4a942a751a7a2b6b2a687b574b5b1a5a172a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5)) = box11394_15_gram19_run0 := by decide +kernel

private def box11394_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram19_run0.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b5814370323241403121304320))).map Grid.toRows)
private def box11394_15_gram19_run32 : Option (Grid 12) := box11394_15_gram19_run32Rows.map Grid.ofRows
private theorem box11394_15_gram19_run32_eq : (box11394_15_gram19_run0.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b5814370323241403121304320)) = box11394_15_gram19_run32 := by decide +kernel

private def box11394_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram19_run32.bind (run row11394Orientation.signs 6 0xba94a472b452b43232417480))).map Grid.toRows)
private def box11394_15_gram19_run64 : Option (Grid 12) := box11394_15_gram19_run64Rows.map Grid.ofRows
private theorem box11394_15_gram19_run64_eq : (box11394_15_gram19_run32.bind (run row11394Orientation.signs 6 0xba94a472b452b43232417480)) = box11394_15_gram19_run64 := by decide +kernel

private theorem box11394_15_gram19_run : box11394_15_gram18_left.bind (run row11394Orientation.signs 70 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b58143703232414031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b1548143b17240314320a4b9b4a942a751a7a2b6b2a687b574b5b1a5a172a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5) = box11394_15_gram19_run64 :=
  run_from_eq row11394Orientation.signs 32 38 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b58143703232414031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b1548143b17240314320a4b9b4a942a751a7a2b6b2a687b574b5b1a5a172a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5 box11394_15_gram19_run0_eq (run_from_eq row11394Orientation.signs 32 6 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b5814370323241403121304320 box11394_15_gram19_run32_eq (box11394_15_gram19_run64_eq))

def box11394_15_gram19 : Tree 12 := .close 70 0xba94a472b452b4323241748087104210a4b9b4a942a7a2b6b2a674b5a27481437032708132414031402181702130432087104210a4b9b4a942a7a2b6b2a674b58143703232414031213043203210a4b9b4a921b842a7a2b6b2a674b582a5b1548143b17240314320a4b9b4a942a751a7a2b6b2a687b574b5b1a5a172a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_15_gram19_checked : box11394_15_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram19_run (by decide +kernel)

private def box11394_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram18_right.bind (run row11394Orientation.signs 15 0x70323270b4a9a475a2b6b27676b574b58732708165bab4a987b5a4b582b5))).map Grid.toRows)
private def box11394_15_gram20_run0 : Option (Grid 12) := box11394_15_gram20_run0Rows.map Grid.ofRows
private theorem box11394_15_gram20_run0_eq : (box11394_15_gram18_right.bind (run row11394Orientation.signs 15 0x70323270b4a9a475a2b6b27676b574b58732708165bab4a987b5a4b582b5)) = box11394_15_gram20_run0 := by decide +kernel

private theorem box11394_15_gram20_run : box11394_15_gram18_right.bind (run row11394Orientation.signs 15 0x70323270b4a9a475a2b6b27676b574b58732708165bab4a987b5a4b582b5) = box11394_15_gram20_run0 :=
  box11394_15_gram20_run0_eq

private def box11394_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram20_run0 0 0 5 10 (80930732220061) false).map Grid.toRows)
private def box11394_15_gram20_left : Option (Grid 12) := box11394_15_gram20_leftRows.map Grid.ofRows
private theorem box11394_15_gram20_left_eq : splitChild? row11394Orientation.signs box11394_15_gram20_run0 0 0 5 10 (80930732220061) false = box11394_15_gram20_left := by decide +kernel

private def box11394_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram20_run0 0 0 5 10 (80930732220061) true).map Grid.toRows)
private def box11394_15_gram20_right : Option (Grid 12) := box11394_15_gram20_rightRows.map Grid.ofRows
private theorem box11394_15_gram20_right_eq : splitChild? row11394Orientation.signs box11394_15_gram20_run0 0 0 5 10 (80930732220061) true = box11394_15_gram20_right := by decide +kernel

private def box11394_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram20_left.bind (run row11394Orientation.signs 11 0x928598a586a582a5a2659254425395ba65ba53a7a7b5))).map Grid.toRows)
private def box11394_15_gram21_run0 : Option (Grid 12) := box11394_15_gram21_run0Rows.map Grid.ofRows
private theorem box11394_15_gram21_run0_eq : (box11394_15_gram20_left.bind (run row11394Orientation.signs 11 0x928598a586a582a5a2659254425395ba65ba53a7a7b5)) = box11394_15_gram21_run0 := by decide +kernel

private theorem box11394_15_gram21_run : box11394_15_gram20_left.bind (run row11394Orientation.signs 11 0x928598a586a582a5a2659254425395ba65ba53a7a7b5) = box11394_15_gram21_run0 :=
  box11394_15_gram21_run0_eq

private def box11394_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram21_run0 0 0 5 11 (-72616243019629) false).map Grid.toRows)
private def box11394_15_gram21_left : Option (Grid 12) := box11394_15_gram21_leftRows.map Grid.ofRows
private theorem box11394_15_gram21_left_eq : splitChild? row11394Orientation.signs box11394_15_gram21_run0 0 0 5 11 (-72616243019629) false = box11394_15_gram21_left := by decide +kernel

private def box11394_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram21_run0 0 0 5 11 (-72616243019629) true).map Grid.toRows)
private def box11394_15_gram21_right : Option (Grid 12) := box11394_15_gram21_rightRows.map Grid.ofRows
private theorem box11394_15_gram21_right_eq : splitChild? row11394Orientation.signs box11394_15_gram21_run0 0 0 5 11 (-72616243019629) true = box11394_15_gram21_right := by decide +kernel

private def box11394_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram21_left.bind (run row11394Orientation.signs 27 0xa29792a6a296928698b597b586a582a5a2857285a26565949254645295ba65ba64ba829698b5a7b587b5a4b564b582b5b8a5b4a5b495))).map Grid.toRows)
private def box11394_15_gram22_run0 : Option (Grid 12) := box11394_15_gram22_run0Rows.map Grid.ofRows
private theorem box11394_15_gram22_run0_eq : (box11394_15_gram21_left.bind (run row11394Orientation.signs 27 0xa29792a6a296928698b597b586a582a5a2857285a26565949254645295ba65ba64ba829698b5a7b587b5a4b564b582b5b8a5b4a5b495)) = box11394_15_gram22_run0 := by decide +kernel

private theorem box11394_15_gram22_run : box11394_15_gram21_left.bind (run row11394Orientation.signs 27 0xa29792a6a296928698b597b586a582a5a2857285a26565949254645295ba65ba64ba829698b5a7b587b5a4b564b582b5b8a5b4a5b495) = box11394_15_gram22_run0 :=
  box11394_15_gram22_run0_eq

def box11394_15_gram22 : Tree 12 := .close 27 0xa29792a6a296928698b597b586a582a5a2857285a26565949254645295ba65ba64ba829698b5a7b587b5a4b564b582b5b8a5b4a5b495
private theorem box11394_15_gram22_checked : box11394_15_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram22_run (by decide +kernel)

private def box11394_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram21_right.bind (run row11394Orientation.signs 23 0xa29792a6a2967296928698b597b576b586a582a5a2857285a2659254865295ba65ba829698b5a7b587b582b5b8a5))).map Grid.toRows)
private def box11394_15_gram23_run0 : Option (Grid 12) := box11394_15_gram23_run0Rows.map Grid.ofRows
private theorem box11394_15_gram23_run0_eq : (box11394_15_gram21_right.bind (run row11394Orientation.signs 23 0xa29792a6a2967296928698b597b576b586a582a5a2857285a2659254865295ba65ba829698b5a7b587b582b5b8a5)) = box11394_15_gram23_run0 := by decide +kernel

private theorem box11394_15_gram23_run : box11394_15_gram21_right.bind (run row11394Orientation.signs 23 0xa29792a6a2967296928698b597b576b586a582a5a2857285a2659254865295ba65ba829698b5a7b587b582b5b8a5) = box11394_15_gram23_run0 :=
  box11394_15_gram23_run0_eq

def box11394_15_gram23 : Tree 12 := .close 23 0xa29792a6a2967296928698b597b576b586a582a5a2857285a2659254865295ba65ba829698b5a7b587b582b5b8a5
private theorem box11394_15_gram23_checked : box11394_15_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram23_run (by decide +kernel)

def box11394_15_gram21 : Tree 12 := .split 11 0x928598a586a582a5a2659254425395ba65ba53a7a7b5 5 11 (-72616243019629) box11394_15_gram22 box11394_15_gram23
private theorem box11394_15_gram21_checked : box11394_15_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram21_run box11394_15_gram21_left_eq box11394_15_gram21_right_eq box11394_15_gram22_checked box11394_15_gram23_checked

private def box11394_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram20_right.bind (run row11394Orientation.signs 32 0x956295212130321092baa2b921b892a751a7a2b6b29697b582a5b1a5b175956492548143a17264522130432095ba65ba64ba92baa4b9b4a964a942b851a7a2b692b6b2a6a7b5a2b5b8a5b4a582a5a475a17232702130))).map Grid.toRows)
private def box11394_15_gram24_run0 : Option (Grid 12) := box11394_15_gram24_run0Rows.map Grid.ofRows
private theorem box11394_15_gram24_run0_eq : (box11394_15_gram20_right.bind (run row11394Orientation.signs 32 0x956295212130321092baa2b921b892a751a7a2b6b29697b582a5b1a5b175956492548143a17264522130432095ba65ba64ba92baa4b9b4a964a942b851a7a2b692b6b2a6a7b5a2b5b8a5b4a582a5a475a17232702130)) = box11394_15_gram24_run0 := by decide +kernel

private def box11394_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram24_run0.bind (run row11394Orientation.signs 11 0x956295212130321092baa2b921b892a751a7a2b6b296))).map Grid.toRows)
private def box11394_15_gram24_run32 : Option (Grid 12) := box11394_15_gram24_run32Rows.map Grid.ofRows
private theorem box11394_15_gram24_run32_eq : (box11394_15_gram24_run0.bind (run row11394Orientation.signs 11 0x956295212130321092baa2b921b892a751a7a2b6b296)) = box11394_15_gram24_run32 := by decide +kernel

private theorem box11394_15_gram24_run : box11394_15_gram20_right.bind (run row11394Orientation.signs 43 0x956295212130321092baa2b921b892a751a7a2b6b29697b582a5b1a5b175956492548143a17264522130432095ba65ba64ba92baa4b9b4a964a942b851a7a2b692b6b2a6a7b5a2b5b8a5b4a582a5a475a17232702130) = box11394_15_gram24_run32 :=
  run_from_eq row11394Orientation.signs 32 11 0x956295212130321092baa2b921b892a751a7a2b6b29697b582a5b1a5b175956492548143a17264522130432095ba65ba64ba92baa4b9b4a964a942b851a7a2b692b6b2a6a7b5a2b5b8a5b4a582a5a475a17232702130 box11394_15_gram24_run0_eq (box11394_15_gram24_run32_eq)

def box11394_15_gram24 : Tree 12 := .close 43 0x956295212130321092baa2b921b892a751a7a2b6b29697b582a5b1a5b175956492548143a17264522130432095ba65ba64ba92baa4b9b4a964a942b851a7a2b692b6b2a6a7b5a2b5b8a5b4a582a5a475a17232702130
private theorem box11394_15_gram24_checked : box11394_15_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram24_run (by decide +kernel)

def box11394_15_gram20 : Tree 12 := .split 15 0x70323270b4a9a475a2b6b27676b574b58732708165bab4a987b5a4b582b5 5 10 (80930732220061) box11394_15_gram21 box11394_15_gram24
private theorem box11394_15_gram20_checked : box11394_15_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram20_run box11394_15_gram20_left_eq box11394_15_gram20_right_eq box11394_15_gram21_checked box11394_15_gram24_checked

def box11394_15_gram18 : Tree 12 := .split 11 0x327021307032327070323270708187a574a570323270 5 11 (-81164217232834) box11394_15_gram19 box11394_15_gram20
private theorem box11394_15_gram18_checked : box11394_15_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram18_run box11394_15_gram18_left_eq box11394_15_gram18_right_eq box11394_15_gram19_checked box11394_15_gram20_checked

def box11394_15_gram8 : Tree 12 := .split 0 0x0 5 10 (63912612131241) box11394_15_gram9 box11394_15_gram18
private theorem box11394_15_gram8_checked : box11394_15_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram8_run box11394_15_gram8_left_eq box11394_15_gram8_right_eq box11394_15_gram9_checked box11394_15_gram18_checked

private def box11394_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram7_right.bind (run row11394Orientation.signs 1 0x7081))).map Grid.toRows)
private def box11394_15_gram25_run0 : Option (Grid 12) := box11394_15_gram25_run0Rows.map Grid.ofRows
private theorem box11394_15_gram25_run0_eq : (box11394_15_gram7_right.bind (run row11394Orientation.signs 1 0x7081)) = box11394_15_gram25_run0 := by decide +kernel

private theorem box11394_15_gram25_run : box11394_15_gram7_right.bind (run row11394Orientation.signs 1 0x7081) = box11394_15_gram25_run0 :=
  box11394_15_gram25_run0_eq

private def box11394_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram25_run0 0 0 5 10 (63912612131241) false).map Grid.toRows)
private def box11394_15_gram25_left : Option (Grid 12) := box11394_15_gram25_leftRows.map Grid.ofRows
private theorem box11394_15_gram25_left_eq : splitChild? row11394Orientation.signs box11394_15_gram25_run0 0 0 5 10 (63912612131241) false = box11394_15_gram25_left := by decide +kernel

private def box11394_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram25_run0 0 0 5 10 (63912612131241) true).map Grid.toRows)
private def box11394_15_gram25_right : Option (Grid 12) := box11394_15_gram25_rightRows.map Grid.ofRows
private theorem box11394_15_gram25_right_eq : splitChild? row11394Orientation.signs box11394_15_gram25_run0 0 0 5 10 (63912612131241) true = box11394_15_gram25_right := by decide +kernel

private def box11394_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram25_left.bind (run row11394Orientation.signs 3 0x873265ba82a5))).map Grid.toRows)
private def box11394_15_gram26_run0 : Option (Grid 12) := box11394_15_gram26_run0Rows.map Grid.ofRows
private theorem box11394_15_gram26_run0_eq : (box11394_15_gram25_left.bind (run row11394Orientation.signs 3 0x873265ba82a5)) = box11394_15_gram26_run0 := by decide +kernel

private theorem box11394_15_gram26_run : box11394_15_gram25_left.bind (run row11394Orientation.signs 3 0x873265ba82a5) = box11394_15_gram26_run0 :=
  box11394_15_gram26_run0_eq

private def box11394_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram26_run0 0 0 5 11 (-46972320380013) false).map Grid.toRows)
private def box11394_15_gram26_left : Option (Grid 12) := box11394_15_gram26_leftRows.map Grid.ofRows
private theorem box11394_15_gram26_left_eq : splitChild? row11394Orientation.signs box11394_15_gram26_run0 0 0 5 11 (-46972320380013) false = box11394_15_gram26_left := by decide +kernel

private def box11394_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram26_run0 0 0 5 11 (-46972320380013) true).map Grid.toRows)
private def box11394_15_gram26_right : Option (Grid 12) := box11394_15_gram26_rightRows.map Grid.ofRows
private theorem box11394_15_gram26_right_eq : splitChild? row11394Orientation.signs box11394_15_gram26_run0 0 0 5 11 (-46972320380013) true = box11394_15_gram26_right := by decide +kernel

private def box11394_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram26_left.bind (run row11394Orientation.signs 23 0x928592549580985090548273506240313270a09690546072506243817081908581734253607295ba65ba53b787b5))).map Grid.toRows)
private def box11394_15_gram27_run0 : Option (Grid 12) := box11394_15_gram27_run0Rows.map Grid.ofRows
private theorem box11394_15_gram27_run0_eq : (box11394_15_gram26_left.bind (run row11394Orientation.signs 23 0x928592549580985090548273506240313270a09690546072506243817081908581734253607295ba65ba53b787b5)) = box11394_15_gram27_run0 := by decide +kernel

private theorem box11394_15_gram27_run : box11394_15_gram26_left.bind (run row11394Orientation.signs 23 0x928592549580985090548273506240313270a09690546072506243817081908581734253607295ba65ba53b787b5) = box11394_15_gram27_run0 :=
  box11394_15_gram27_run0_eq

private def box11394_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram27_run0 0 0 5 10 (46894492042421) false).map Grid.toRows)
private def box11394_15_gram27_left : Option (Grid 12) := box11394_15_gram27_leftRows.map Grid.ofRows
private theorem box11394_15_gram27_left_eq : splitChild? row11394Orientation.signs box11394_15_gram27_run0 0 0 5 10 (46894492042421) false = box11394_15_gram27_left := by decide +kernel

private def box11394_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram27_run0 0 0 5 10 (46894492042421) true).map Grid.toRows)
private def box11394_15_gram27_right : Option (Grid 12) := box11394_15_gram27_rightRows.map Grid.ofRows
private theorem box11394_15_gram27_right_eq : splitChild? row11394Orientation.signs box11394_15_gram27_run0 0 0 5 10 (46894492042421) true = box11394_15_gram27_right := by decide +kernel

private def box11394_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram27_left.bind (run row11394Orientation.signs 15 0x98628652829098ba65ba90b8b09898a682969286b8a586a582a5b0a5a085))).map Grid.toRows)
private def box11394_15_gram28_run0 : Option (Grid 12) := box11394_15_gram28_run0Rows.map Grid.ofRows
private theorem box11394_15_gram28_run0_eq : (box11394_15_gram27_left.bind (run row11394Orientation.signs 15 0x98628652829098ba65ba90b8b09898a682969286b8a586a582a5b0a5a085)) = box11394_15_gram28_run0 := by decide +kernel

private theorem box11394_15_gram28_run : box11394_15_gram27_left.bind (run row11394Orientation.signs 15 0x98628652829098ba65ba90b8b09898a682969286b8a586a582a5b0a5a085) = box11394_15_gram28_run0 :=
  box11394_15_gram28_run0_eq

def box11394_15_gram28 : Tree 12 := .close 15 0x98628652829098ba65ba90b8b09898a682969286b8a586a582a5b0a5a085
private theorem box11394_15_gram28_checked : box11394_15_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram28_run (by decide +kernel)

private def box11394_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram27_right.bind (run row11394Orientation.signs 22 0x7065769476926592645264ba92ba42a7b2a6a296928697b5a4b574b564b586a582a5b495a265925495ba65ba))).map Grid.toRows)
private def box11394_15_gram29_run0 : Option (Grid 12) := box11394_15_gram29_run0Rows.map Grid.ofRows
private theorem box11394_15_gram29_run0_eq : (box11394_15_gram27_right.bind (run row11394Orientation.signs 22 0x7065769476926592645264ba92ba42a7b2a6a296928697b5a4b574b564b586a582a5b495a265925495ba65ba)) = box11394_15_gram29_run0 := by decide +kernel

private theorem box11394_15_gram29_run : box11394_15_gram27_right.bind (run row11394Orientation.signs 22 0x7065769476926592645264ba92ba42a7b2a6a296928697b5a4b574b564b586a582a5b495a265925495ba65ba) = box11394_15_gram29_run0 :=
  box11394_15_gram29_run0_eq

def box11394_15_gram29 : Tree 12 := .close 22 0x7065769476926592645264ba92ba42a7b2a6a296928697b5a4b574b564b586a582a5b495a265925495ba65ba
private theorem box11394_15_gram29_checked : box11394_15_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram29_run (by decide +kernel)

def box11394_15_gram27 : Tree 12 := .split 23 0x928592549580985090548273506240313270a09690546072506243817081908581734253607295ba65ba53b787b5 5 10 (46894492042421) box11394_15_gram28 box11394_15_gram29
private theorem box11394_15_gram27_checked : box11394_15_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram27_run box11394_15_gram27_left_eq box11394_15_gram27_right_eq box11394_15_gram28_checked box11394_15_gram29_checked

private def box11394_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram26_right.bind (run row11394Orientation.signs 22 0x70657692659292baa2969286b276a27698b597b586a592548273425376ba95ba65ba95b753b7a7b587b576b5))).map Grid.toRows)
private def box11394_15_gram30_run0 : Option (Grid 12) := box11394_15_gram30_run0Rows.map Grid.ofRows
private theorem box11394_15_gram30_run0_eq : (box11394_15_gram26_right.bind (run row11394Orientation.signs 22 0x70657692659292baa2969286b276a27698b597b586a592548273425376ba95ba65ba95b753b7a7b587b576b5)) = box11394_15_gram30_run0 := by decide +kernel

private theorem box11394_15_gram30_run : box11394_15_gram26_right.bind (run row11394Orientation.signs 22 0x70657692659292baa2969286b276a27698b597b586a592548273425376ba95ba65ba95b753b7a7b587b576b5) = box11394_15_gram30_run0 :=
  box11394_15_gram30_run0_eq

def box11394_15_gram30 : Tree 12 := .close 22 0x70657692659292baa2969286b276a27698b597b586a592548273425376ba95ba65ba95b753b7a7b587b576b5
private theorem box11394_15_gram30_checked : box11394_15_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram30_run (by decide +kernel)

def box11394_15_gram26 : Tree 12 := .split 3 0x873265ba82a5 5 11 (-46972320380013) box11394_15_gram27 box11394_15_gram30
private theorem box11394_15_gram26_checked : box11394_15_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram26_run box11394_15_gram26_left_eq box11394_15_gram26_right_eq box11394_15_gram27_checked box11394_15_gram30_checked

private def box11394_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram25_right.bind (run row11394Orientation.signs 4 0x51a7a17221303270))).map Grid.toRows)
private def box11394_15_gram31_run0 : Option (Grid 12) := box11394_15_gram31_run0Rows.map Grid.ofRows
private theorem box11394_15_gram31_run0_eq : (box11394_15_gram25_right.bind (run row11394Orientation.signs 4 0x51a7a17221303270)) = box11394_15_gram31_run0 := by decide +kernel

private theorem box11394_15_gram31_run : box11394_15_gram25_right.bind (run row11394Orientation.signs 4 0x51a7a17221303270) = box11394_15_gram31_run0 :=
  box11394_15_gram31_run0_eq

private def box11394_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram31_run0 0 0 5 11 (-46972320380013) false).map Grid.toRows)
private def box11394_15_gram31_left : Option (Grid 12) := box11394_15_gram31_leftRows.map Grid.ofRows
private theorem box11394_15_gram31_left_eq : splitChild? row11394Orientation.signs box11394_15_gram31_run0 0 0 5 11 (-46972320380013) false = box11394_15_gram31_left := by decide +kernel

private def box11394_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram31_run0 0 0 5 11 (-46972320380013) true).map Grid.toRows)
private def box11394_15_gram31_right : Option (Grid 12) := box11394_15_gram31_rightRows.map Grid.ofRows
private theorem box11394_15_gram31_right_eq : splitChild? row11394Orientation.signs box11394_15_gram31_run0 0 0 5 11 (-46972320380013) true = box11394_15_gram31_right := by decide +kernel

private def box11394_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram31_left.bind (run row11394Orientation.signs 4 0x21303270708187b5))).map Grid.toRows)
private def box11394_15_gram32_run0 : Option (Grid 12) := box11394_15_gram32_run0Rows.map Grid.ofRows
private theorem box11394_15_gram32_run0_eq : (box11394_15_gram31_left.bind (run row11394Orientation.signs 4 0x21303270708187b5)) = box11394_15_gram32_run0 := by decide +kernel

private theorem box11394_15_gram32_run : box11394_15_gram31_left.bind (run row11394Orientation.signs 4 0x21303270708187b5) = box11394_15_gram32_run0 :=
  box11394_15_gram32_run0_eq

private def box11394_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram32_run0 0 0 5 10 (80930732220061) false).map Grid.toRows)
private def box11394_15_gram32_left : Option (Grid 12) := box11394_15_gram32_leftRows.map Grid.ofRows
private theorem box11394_15_gram32_left_eq : splitChild? row11394Orientation.signs box11394_15_gram32_run0 0 0 5 10 (80930732220061) false = box11394_15_gram32_left := by decide +kernel

private def box11394_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram32_run0 0 0 5 10 (80930732220061) true).map Grid.toRows)
private def box11394_15_gram32_right : Option (Grid 12) := box11394_15_gram32_rightRows.map Grid.ofRows
private theorem box11394_15_gram32_right_eq : splitChild? row11394Orientation.signs box11394_15_gram32_run0 0 0 5 10 (80930732220061) true = box11394_15_gram32_right := by decide +kernel

private def box11394_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram32_left.bind (run row11394Orientation.signs 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7))).map Grid.toRows)
private def box11394_15_gram33_run0 : Option (Grid 12) := box11394_15_gram33_run0Rows.map Grid.ofRows
private theorem box11394_15_gram33_run0_eq : (box11394_15_gram32_left.bind (run row11394Orientation.signs 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7)) = box11394_15_gram33_run0 := by decide +kernel

private theorem box11394_15_gram33_run : box11394_15_gram32_left.bind (run row11394Orientation.signs 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7) = box11394_15_gram33_run0 :=
  box11394_15_gram33_run0_eq

def box11394_15_gram33 : Tree 12 := .close 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7
private theorem box11394_15_gram33_checked : box11394_15_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram33_run (by decide +kernel)

private def box11394_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram32_right.bind (run row11394Orientation.signs 32 0x926565929562928682718750213081437081324187502130432081433241403121304320928532414031432098b586a582a5a2659254425395ba65ba53a7a7b5b8a5))).map Grid.toRows)
private def box11394_15_gram34_run0 : Option (Grid 12) := box11394_15_gram34_run0Rows.map Grid.ofRows
private theorem box11394_15_gram34_run0_eq : (box11394_15_gram32_right.bind (run row11394Orientation.signs 32 0x926565929562928682718750213081437081324187502130432081433241403121304320928532414031432098b586a582a5a2659254425395ba65ba53a7a7b5b8a5)) = box11394_15_gram34_run0 := by decide +kernel

private def box11394_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram34_run0.bind (run row11394Orientation.signs 1 0x9265))).map Grid.toRows)
private def box11394_15_gram34_run32 : Option (Grid 12) := box11394_15_gram34_run32Rows.map Grid.ofRows
private theorem box11394_15_gram34_run32_eq : (box11394_15_gram34_run0.bind (run row11394Orientation.signs 1 0x9265)) = box11394_15_gram34_run32 := by decide +kernel

private theorem box11394_15_gram34_run : box11394_15_gram32_right.bind (run row11394Orientation.signs 33 0x926565929562928682718750213081437081324187502130432081433241403121304320928532414031432098b586a582a5a2659254425395ba65ba53a7a7b5b8a5) = box11394_15_gram34_run32 :=
  run_from_eq row11394Orientation.signs 32 1 0x926565929562928682718750213081437081324187502130432081433241403121304320928532414031432098b586a582a5a2659254425395ba65ba53a7a7b5b8a5 box11394_15_gram34_run0_eq (box11394_15_gram34_run32_eq)

def box11394_15_gram34 : Tree 12 := .close 33 0x926565929562928682718750213081437081324187502130432081433241403121304320928532414031432098b586a582a5a2659254425395ba65ba53a7a7b5b8a5
private theorem box11394_15_gram34_checked : box11394_15_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram34_run (by decide +kernel)

def box11394_15_gram32 : Tree 12 := .split 4 0x21303270708187b5 5 10 (80930732220061) box11394_15_gram33 box11394_15_gram34
private theorem box11394_15_gram32_checked : box11394_15_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram32_run box11394_15_gram32_left_eq box11394_15_gram32_right_eq box11394_15_gram33_checked box11394_15_gram34_checked

private def box11394_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram31_right.bind (run row11394Orientation.signs 32 0x70657694976474836452657176514320421064ba51a7a176b475a475748364526152657140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543b561754253615295ba65ba53b787b574b5))).map Grid.toRows)
private def box11394_15_gram35_run0 : Option (Grid 12) := box11394_15_gram35_run0Rows.map Grid.ofRows
private theorem box11394_15_gram35_run0_eq : (box11394_15_gram31_right.bind (run row11394Orientation.signs 32 0x70657694976474836452657176514320421064ba51a7a176b475a475748364526152657140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543b561754253615295ba65ba53b787b574b5)) = box11394_15_gram35_run0 := by decide +kernel

private def box11394_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram35_run0.bind (run row11394Orientation.signs 15 0x70657694976474836452657176514320421064ba51a7a176b475a4757483))).map Grid.toRows)
private def box11394_15_gram35_run32 : Option (Grid 12) := box11394_15_gram35_run32Rows.map Grid.ofRows
private theorem box11394_15_gram35_run32_eq : (box11394_15_gram35_run0.bind (run row11394Orientation.signs 15 0x70657694976474836452657176514320421064ba51a7a176b475a4757483)) = box11394_15_gram35_run32 := by decide +kernel

private theorem box11394_15_gram35_run : box11394_15_gram31_right.bind (run row11394Orientation.signs 47 0x70657694976474836452657176514320421064ba51a7a176b475a475748364526152657140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543b561754253615295ba65ba53b787b574b5) = box11394_15_gram35_run32 :=
  run_from_eq row11394Orientation.signs 32 15 0x70657694976474836452657176514320421064ba51a7a176b475a475748364526152657140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543b561754253615295ba65ba53b787b574b5 box11394_15_gram35_run0_eq (box11394_15_gram35_run32_eq)

def box11394_15_gram35 : Tree 12 := .close 47 0x70657694976474836452657176514320421064ba51a7a176b475a475748364526152657140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543b561754253615295ba65ba53b787b574b5
private theorem box11394_15_gram35_checked : box11394_15_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram35_run (by decide +kernel)

def box11394_15_gram31 : Tree 12 := .split 4 0x51a7a17221303270 5 11 (-46972320380013) box11394_15_gram32 box11394_15_gram35
private theorem box11394_15_gram31_checked : box11394_15_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram31_run box11394_15_gram31_left_eq box11394_15_gram31_right_eq box11394_15_gram32_checked box11394_15_gram35_checked

def box11394_15_gram25 : Tree 12 := .split 1 0x7081 5 10 (63912612131241) box11394_15_gram26 box11394_15_gram31
private theorem box11394_15_gram25_checked : box11394_15_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram25_run box11394_15_gram25_left_eq box11394_15_gram25_right_eq box11394_15_gram26_checked box11394_15_gram31_checked

def box11394_15_gram7 : Tree 12 := .split 0 0x0 5 11 (-64068268806423) box11394_15_gram8 box11394_15_gram25
private theorem box11394_15_gram7_checked : box11394_15_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11394_15_gram7_run box11394_15_gram7_left_eq box11394_15_gram7_right_eq box11394_15_gram8_checked box11394_15_gram25_checked

private def box11394_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram6_right.bind (run row11394Orientation.signs 32 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a27132414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241425353a853a7a175))).map Grid.toRows)
private def box11394_15_gram36_run0 : Option (Grid 12) := box11394_15_gram36_run0Rows.map Grid.ofRows
private theorem box11394_15_gram36_run0_eq : (box11394_15_gram6_right.bind (run row11394Orientation.signs 32 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a27132414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241425353a853a7a175)) = box11394_15_gram36_run0 := by decide +kernel

private def box11394_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram36_run0.bind (run row11394Orientation.signs 17 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a2713241))).map Grid.toRows)
private def box11394_15_gram36_run32 : Option (Grid 12) := box11394_15_gram36_run32Rows.map Grid.ofRows
private theorem box11394_15_gram36_run32_eq : (box11394_15_gram36_run0.bind (run row11394Orientation.signs 17 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a2713241)) = box11394_15_gram36_run32 := by decide +kernel

private theorem box11394_15_gram36_run : box11394_15_gram6_right.bind (run row11394Orientation.signs 49 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a27132414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241425353a853a7a175) = box11394_15_gram36_run32 :=
  run_from_eq row11394Orientation.signs 32 17 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a27132414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241425353a853a7a175 box11394_15_gram36_run0_eq (box11394_15_gram36_run32_eq)

private def box11394_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram36_run32 0 0 5 11 (-64068268806423) false).map Grid.toRows)
private def box11394_15_gram36_left : Option (Grid 12) := box11394_15_gram36_leftRows.map Grid.ofRows
private theorem box11394_15_gram36_left_eq : splitChild? row11394Orientation.signs box11394_15_gram36_run32 0 0 5 11 (-64068268806423) false = box11394_15_gram36_left := by decide +kernel

private def box11394_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_15_gram36_run32 0 0 5 11 (-64068268806423) true).map Grid.toRows)
private def box11394_15_gram36_right : Option (Grid 12) := box11394_15_gram36_rightRows.map Grid.ofRows
private theorem box11394_15_gram36_right_eq : splitChild? row11394Orientation.signs box11394_15_gram36_run32 0 0 5 11 (-64068268806423) true = box11394_15_gram36_right := by decide +kernel

private def box11394_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram36_left.bind (run row11394Orientation.signs 30 0x219442a321a39152a3423241213043204210321095ba92ba42baa4b9b4a921b851a7a2b692b6b2a6a4b5a2b582b5b4a582a5b1a5a385b183a172a571))).map Grid.toRows)
private def box11394_15_gram37_run0 : Option (Grid 12) := box11394_15_gram37_run0Rows.map Grid.ofRows
private theorem box11394_15_gram37_run0_eq : (box11394_15_gram36_left.bind (run row11394Orientation.signs 30 0x219442a321a39152a3423241213043204210321095ba92ba42baa4b9b4a921b851a7a2b692b6b2a6a4b5a2b582b5b4a582a5b1a5a385b183a172a571)) = box11394_15_gram37_run0 := by decide +kernel

private theorem box11394_15_gram37_run : box11394_15_gram36_left.bind (run row11394Orientation.signs 30 0x219442a321a39152a3423241213043204210321095ba92ba42baa4b9b4a921b851a7a2b692b6b2a6a4b5a2b582b5b4a582a5b1a5a385b183a172a571) = box11394_15_gram37_run0 :=
  box11394_15_gram37_run0_eq

def box11394_15_gram37 : Tree 12 := .close 30 0x219442a321a39152a3423241213043204210321095ba92ba42baa4b9b4a921b851a7a2b692b6b2a6a4b5a2b582b5b4a582a5b1a5a385b183a172a571
private theorem box11394_15_gram37_checked : box11394_15_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_15_gram37_run (by decide +kernel)

private def box11394_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram36_right.bind (run row11394Orientation.signs 32 0x105451b2b1324031402121304320321042b821b8b2a682a5b1a5a285b175a172a57182718170214021308710b4a951a7a2b6b2a687b5a4b58143a17270327081a571a27132414031402121304320))).map Grid.toRows)
private def box11394_15_gram38_run0 : Option (Grid 12) := box11394_15_gram38_run0Rows.map Grid.ofRows
private theorem box11394_15_gram38_run0_eq : (box11394_15_gram36_right.bind (run row11394Orientation.signs 32 0x105451b2b1324031402121304320321042b821b8b2a682a5b1a5a285b175a172a57182718170214021308710b4a951a7a2b6b2a687b5a4b58143a17270327081a571a27132414031402121304320)) = box11394_15_gram38_run0 := by decide +kernel

private def box11394_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_15_gram38_run0.bind (run row11394Orientation.signs 7 0x105451b2b1324031402121304320))).map Grid.toRows)
private def box11394_15_gram38_run32 : Option (Grid 12) := box11394_15_gram38_run32Rows.map Grid.ofRows
private theorem box11394_15_gram38_run32_eq : (box11394_15_gram38_run0.bind (run row11394Orientation.signs 7 0x105451b2b1324031402121304320)) = box11394_15_gram38_run32 := by decide +kernel

private theorem box11394_15_gram38_run : box11394_15_gram36_right.bind (run row11394Orientation.signs 39 0x105451b2b1324031402121304320321042b821b8b2a682a5b1a5a285b175a172a57182718170214021308710b4a951a7a2b6b2a687b5a4b58143a17270327081a571a27132414031402121304320) = box11394_15_gram38_run32 :=
  run_from_eq row11394Orientation.signs 32 7 0x105451b2b1324031402121304320321042b821b8b2a682a5b1a5a285b175a172a57182718170214021308710b4a951a7a2b6b2a687b5a4b58143a17270327081a571a27132414031402121304320 box11394_15_gram38_run0_eq (box11394_15_gram38_run32_eq)

def box11394_15_gram38 : Tree 12 := .close 39 0x105451b2b1324031402121304320321042b821b8b2a682a5b1a5a285b175a172a57182718170214021308710b4a951a7a2b6b2a687b5a4b58143a17270327081a571a27132414031402121304320
private theorem box11394_15_gram38_checked : box11394_15_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box11394_15_gram38_run (by decide +kernel)

def box11394_15_gram36 : Tree 12 := .split 49 0xa2b6b2a68143a2713241403121304320a2b6b2a63241403121304320a172a27132414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241425353a853a7a175 5 11 (-64068268806423) box11394_15_gram37 box11394_15_gram38
private theorem box11394_15_gram36_checked : box11394_15_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram36_run box11394_15_gram36_left_eq box11394_15_gram36_right_eq box11394_15_gram37_checked box11394_15_gram38_checked

def box11394_15_gram6 : Tree 12 := .split 1 0x2130 5 10 (97948852308881) box11394_15_gram7 box11394_15_gram36
theorem box11394_15_gram6_checked : box11394_15_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_15_gram6_run box11394_15_gram6_left_eq box11394_15_gram6_right_eq box11394_15_gram7_checked box11394_15_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
