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
private def box12112_24_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram879_right.bind (run row12112Orientation.signs 15 0x321072832130421032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_24_gram981_run0 : Option (Grid 12) := box12112_24_gram981_run0Rows.map Grid.ofRows
private theorem box12112_24_gram981_run0_eq : (box12112_24_gram879_right.bind (run row12112Orientation.signs 15 0x321072832130421032102130321021303210613021303210603272302130)) = box12112_24_gram981_run0 := by decide +kernel

private theorem box12112_24_gram981_run : box12112_24_gram879_right.bind (run row12112Orientation.signs 15 0x321072832130421032102130321021303210613021303210603272302130) = box12112_24_gram981_run0 :=
  box12112_24_gram981_run0_eq

private def box12112_24_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram981_run0 0 0 3 6 (66548568056155) false).map Grid.toRows)
private def box12112_24_gram981_left : Option (Grid 12) := box12112_24_gram981_leftRows.map Grid.ofRows
private theorem box12112_24_gram981_left_eq : splitChild? row12112Orientation.signs box12112_24_gram981_run0 0 0 3 6 (66548568056155) false = box12112_24_gram981_left := by decide +kernel

private def box12112_24_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram981_run0 0 0 3 6 (66548568056155) true).map Grid.toRows)
private def box12112_24_gram981_right : Option (Grid 12) := box12112_24_gram981_rightRows.map Grid.ofRows
private theorem box12112_24_gram981_right_eq : splitChild? row12112Orientation.signs box12112_24_gram981_run0 0 0 3 6 (66548568056155) true = box12112_24_gram981_right := by decide +kernel

private def box12112_24_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram981_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032))).map Grid.toRows)
private def box12112_24_gram982_run0 : Option (Grid 12) := box12112_24_gram982_run0Rows.map Grid.ofRows
private theorem box12112_24_gram982_run0_eq : (box12112_24_gram981_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032)) = box12112_24_gram982_run0 := by decide +kernel

private theorem box12112_24_gram982_run : box12112_24_gram981_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032) = box12112_24_gram982_run0 :=
  box12112_24_gram982_run0_eq

private def box12112_24_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram982_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
private def box12112_24_gram982_left : Option (Grid 12) := box12112_24_gram982_leftRows.map Grid.ofRows
private theorem box12112_24_gram982_left_eq : splitChild? row12112Orientation.signs box12112_24_gram982_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram982_left := by decide +kernel

private def box12112_24_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram982_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
private def box12112_24_gram982_right : Option (Grid 12) := box12112_24_gram982_rightRows.map Grid.ofRows
private theorem box12112_24_gram982_right_eq : splitChild? row12112Orientation.signs box12112_24_gram982_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram982_right := by decide +kernel

private def box12112_24_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram982_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram983_run0 : Option (Grid 12) := box12112_24_gram983_run0Rows.map Grid.ofRows
private theorem box12112_24_gram983_run0_eq : (box12112_24_gram982_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram983_run0 := by decide +kernel

private theorem box12112_24_gram983_run : box12112_24_gram982_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram983_run0 :=
  box12112_24_gram983_run0_eq

private def box12112_24_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram983_run0 0 0 3 6 (42905690736319) false).map Grid.toRows)
private def box12112_24_gram983_left : Option (Grid 12) := box12112_24_gram983_leftRows.map Grid.ofRows
private theorem box12112_24_gram983_left_eq : splitChild? row12112Orientation.signs box12112_24_gram983_run0 0 0 3 6 (42905690736319) false = box12112_24_gram983_left := by decide +kernel

private def box12112_24_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram983_run0 0 0 3 6 (42905690736319) true).map Grid.toRows)
private def box12112_24_gram983_right : Option (Grid 12) := box12112_24_gram983_rightRows.map Grid.ofRows
private theorem box12112_24_gram983_right_eq : splitChild? row12112Orientation.signs box12112_24_gram983_run0 0 0 3 6 (42905690736319) true = box12112_24_gram983_right := by decide +kernel

private theorem box12112_24_gram984_run : box12112_24_gram983_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram983_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram983_left

private def box12112_24_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram983_left 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram984_left : Option (Grid 12) := box12112_24_gram984_leftRows.map Grid.ofRows
private theorem box12112_24_gram984_left_eq : splitChild? row12112Orientation.signs box12112_24_gram983_left 0 0 2 8 (-94769787918477) false = box12112_24_gram984_left := by decide +kernel

private def box12112_24_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram983_left 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram984_right : Option (Grid 12) := box12112_24_gram984_rightRows.map Grid.ofRows
private theorem box12112_24_gram984_right_eq : splitChild? row12112Orientation.signs box12112_24_gram983_left 0 0 2 8 (-94769787918477) true = box12112_24_gram984_right := by decide +kernel

private def box12112_24_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram984_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_24_gram985_run0 : Option (Grid 12) := box12112_24_gram985_run0Rows.map Grid.ofRows
private theorem box12112_24_gram985_run0_eq : (box12112_24_gram984_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_24_gram985_run0 := by decide +kernel

private theorem box12112_24_gram985_run : box12112_24_gram984_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_24_gram985_run0 :=
  box12112_24_gram985_run0_eq

private def box12112_24_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram985_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram985_left : Option (Grid 12) := box12112_24_gram985_leftRows.map Grid.ofRows
private theorem box12112_24_gram985_left_eq : splitChild? row12112Orientation.signs box12112_24_gram985_run0 0 0 3 6 (31084252076401) false = box12112_24_gram985_left := by decide +kernel

private def box12112_24_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram985_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram985_right : Option (Grid 12) := box12112_24_gram985_rightRows.map Grid.ofRows
private theorem box12112_24_gram985_right_eq : splitChild? row12112Orientation.signs box12112_24_gram985_run0 0 0 3 6 (31084252076401) true = box12112_24_gram985_right := by decide +kernel

private def box12112_24_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram985_left.bind (run row12112Orientation.signs 8 0x92719183867370639362906276326032))).map Grid.toRows)
private def box12112_24_gram986_run0 : Option (Grid 12) := box12112_24_gram986_run0Rows.map Grid.ofRows
private theorem box12112_24_gram986_run0_eq : (box12112_24_gram985_left.bind (run row12112Orientation.signs 8 0x92719183867370639362906276326032)) = box12112_24_gram986_run0 := by decide +kernel

private theorem box12112_24_gram986_run : box12112_24_gram985_left.bind (run row12112Orientation.signs 8 0x92719183867370639362906276326032) = box12112_24_gram986_run0 :=
  box12112_24_gram986_run0_eq

private def box12112_24_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram986_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram986_left : Option (Grid 12) := box12112_24_gram986_leftRows.map Grid.ofRows
private theorem box12112_24_gram986_left_eq : splitChild? row12112Orientation.signs box12112_24_gram986_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram986_left := by decide +kernel

private def box12112_24_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram986_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram986_right : Option (Grid 12) := box12112_24_gram986_rightRows.map Grid.ofRows
private theorem box12112_24_gram986_right_eq : splitChild? row12112Orientation.signs box12112_24_gram986_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram986_right := by decide +kernel

private def box12112_24_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram986_left.bind (run row12112Orientation.signs 4 0x8032829692868632))).map Grid.toRows)
private def box12112_24_gram987_run0 : Option (Grid 12) := box12112_24_gram987_run0Rows.map Grid.ofRows
private theorem box12112_24_gram987_run0_eq : (box12112_24_gram986_left.bind (run row12112Orientation.signs 4 0x8032829692868632)) = box12112_24_gram987_run0 := by decide +kernel

private theorem box12112_24_gram987_run : box12112_24_gram986_left.bind (run row12112Orientation.signs 4 0x8032829692868632) = box12112_24_gram987_run0 :=
  box12112_24_gram987_run0_eq

def box12112_24_gram987 : Tree 12 := .close 4 0x8032829692868632
private theorem box12112_24_gram987_checked : box12112_24_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram986_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram987_run (by decide +kernel)

private def box12112_24_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram986_right.bind (run row12112Orientation.signs 2 0x86909071))).map Grid.toRows)
private def box12112_24_gram988_run0 : Option (Grid 12) := box12112_24_gram988_run0Rows.map Grid.ofRows
private theorem box12112_24_gram988_run0_eq : (box12112_24_gram986_right.bind (run row12112Orientation.signs 2 0x86909071)) = box12112_24_gram988_run0 := by decide +kernel

private theorem box12112_24_gram988_run : box12112_24_gram986_right.bind (run row12112Orientation.signs 2 0x86909071) = box12112_24_gram988_run0 :=
  box12112_24_gram988_run0_eq

private def box12112_24_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram988_run0 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram988_left : Option (Grid 12) := box12112_24_gram988_leftRows.map Grid.ofRows
private theorem box12112_24_gram988_left_eq : splitChild? row12112Orientation.signs box12112_24_gram988_run0 0 0 2 3 (96954851883740) false = box12112_24_gram988_left := by decide +kernel

private def box12112_24_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram988_run0 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram988_right : Option (Grid 12) := box12112_24_gram988_rightRows.map Grid.ofRows
private theorem box12112_24_gram988_right_eq : splitChild? row12112Orientation.signs box12112_24_gram988_run0 0 0 2 3 (96954851883740) true = box12112_24_gram988_right := by decide +kernel

private def box12112_24_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram988_left.bind (run row12112Orientation.signs 27 0x964164306194918381634063936264324031432142109286439142514031869043109183936290628632813261325132603240212130))).map Grid.toRows)
private def box12112_24_gram989_run0 : Option (Grid 12) := box12112_24_gram989_run0Rows.map Grid.ofRows
private theorem box12112_24_gram989_run0_eq : (box12112_24_gram988_left.bind (run row12112Orientation.signs 27 0x964164306194918381634063936264324031432142109286439142514031869043109183936290628632813261325132603240212130)) = box12112_24_gram989_run0 := by decide +kernel

private theorem box12112_24_gram989_run : box12112_24_gram988_left.bind (run row12112Orientation.signs 27 0x964164306194918381634063936264324031432142109286439142514031869043109183936290628632813261325132603240212130) = box12112_24_gram989_run0 :=
  box12112_24_gram989_run0_eq

def box12112_24_gram989 : Tree 12 := .close 27 0x964164306194918381634063936264324031432142109286439142514031869043109183936290628632813261325132603240212130
private theorem box12112_24_gram989_checked : box12112_24_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram988_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram989_run (by decide +kernel)

private def box12112_24_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram988_right.bind (run row12112Orientation.signs 18 0x918381638692938293626132927121303210819692867283918393628632813261322130))).map Grid.toRows)
private def box12112_24_gram990_run0 : Option (Grid 12) := box12112_24_gram990_run0Rows.map Grid.ofRows
private theorem box12112_24_gram990_run0_eq : (box12112_24_gram988_right.bind (run row12112Orientation.signs 18 0x918381638692938293626132927121303210819692867283918393628632813261322130)) = box12112_24_gram990_run0 := by decide +kernel

private theorem box12112_24_gram990_run : box12112_24_gram988_right.bind (run row12112Orientation.signs 18 0x918381638692938293626132927121303210819692867283918393628632813261322130) = box12112_24_gram990_run0 :=
  box12112_24_gram990_run0_eq

def box12112_24_gram990 : Tree 12 := .close 18 0x918381638692938293626132927121303210819692867283918393628632813261322130
private theorem box12112_24_gram990_checked : box12112_24_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram988_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram990_run (by decide +kernel)

def box12112_24_gram988 : Tree 12 := .split 2 0x86909071 2 3 (96954851883740) box12112_24_gram989 box12112_24_gram990
private theorem box12112_24_gram988_checked : box12112_24_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram986_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram988_run box12112_24_gram988_left_eq box12112_24_gram988_right_eq box12112_24_gram989_checked box12112_24_gram990_checked

def box12112_24_gram986 : Tree 12 := .split 8 0x92719183867370639362906276326032 2 8 (-106133392324147) box12112_24_gram987 box12112_24_gram988
private theorem box12112_24_gram986_checked : box12112_24_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram985_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram986_run box12112_24_gram986_left_eq box12112_24_gram986_right_eq box12112_24_gram987_checked box12112_24_gram988_checked

private def box12112_24_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram985_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_24_gram991_run0 : Option (Grid 12) := box12112_24_gram991_run0Rows.map Grid.ofRows
private theorem box12112_24_gram991_run0_eq : (box12112_24_gram985_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_24_gram991_run0 := by decide +kernel

private theorem box12112_24_gram991_run : box12112_24_gram985_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_24_gram991_run0 :=
  box12112_24_gram991_run0_eq

private def box12112_24_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram991_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram991_left : Option (Grid 12) := box12112_24_gram991_leftRows.map Grid.ofRows
private theorem box12112_24_gram991_left_eq : splitChild? row12112Orientation.signs box12112_24_gram991_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram991_left := by decide +kernel

private def box12112_24_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram991_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram991_right : Option (Grid 12) := box12112_24_gram991_rightRows.map Grid.ofRows
private theorem box12112_24_gram991_right_eq : splitChild? row12112Orientation.signs box12112_24_gram991_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram991_right := by decide +kernel

private def box12112_24_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram991_left.bind (run row12112Orientation.signs 11 0x81968193918393629271819692867283918386328132))).map Grid.toRows)
private def box12112_24_gram992_run0 : Option (Grid 12) := box12112_24_gram992_run0Rows.map Grid.ofRows
private theorem box12112_24_gram992_run0_eq : (box12112_24_gram991_left.bind (run row12112Orientation.signs 11 0x81968193918393629271819692867283918386328132)) = box12112_24_gram992_run0 := by decide +kernel

private theorem box12112_24_gram992_run : box12112_24_gram991_left.bind (run row12112Orientation.signs 11 0x81968193918393629271819692867283918386328132) = box12112_24_gram992_run0 :=
  box12112_24_gram992_run0_eq

def box12112_24_gram992 : Tree 12 := .close 11 0x81968193918393629271819692867283918386328132
private theorem box12112_24_gram992_checked : box12112_24_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram991_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram992_run (by decide +kernel)

private theorem box12112_24_gram993_run : box12112_24_gram991_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram991_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram991_right

private def box12112_24_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram991_right 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram993_left : Option (Grid 12) := box12112_24_gram993_leftRows.map Grid.ofRows
private theorem box12112_24_gram993_left_eq : splitChild? row12112Orientation.signs box12112_24_gram991_right 0 0 2 3 (96954851883740) false = box12112_24_gram993_left := by decide +kernel

private def box12112_24_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram991_right 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram993_right : Option (Grid 12) := box12112_24_gram993_rightRows.map Grid.ofRows
private theorem box12112_24_gram993_right_eq : splitChild? row12112Orientation.signs box12112_24_gram991_right 0 0 2 3 (96954851883740) true = box12112_24_gram993_right := by decide +kernel

private def box12112_24_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram993_left.bind (run row12112Orientation.signs 10 0x6194643040314321439142519183936281325132))).map Grid.toRows)
private def box12112_24_gram994_run0 : Option (Grid 12) := box12112_24_gram994_run0Rows.map Grid.ofRows
private theorem box12112_24_gram994_run0_eq : (box12112_24_gram993_left.bind (run row12112Orientation.signs 10 0x6194643040314321439142519183936281325132)) = box12112_24_gram994_run0 := by decide +kernel

private theorem box12112_24_gram994_run : box12112_24_gram993_left.bind (run row12112Orientation.signs 10 0x6194643040314321439142519183936281325132) = box12112_24_gram994_run0 :=
  box12112_24_gram994_run0_eq

def box12112_24_gram994 : Tree 12 := .close 10 0x6194643040314321439142519183936281325132
private theorem box12112_24_gram994_checked : box12112_24_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram993_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram994_run (by decide +kernel)

private def box12112_24_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram993_right.bind (run row12112Orientation.signs 32 0x8196619481939183816393829362643281326132927142514321869021304210321092868632513260324391907142514031869021304310321072839183718370639062763281325132603240212130))).map Grid.toRows)
private def box12112_24_gram995_run0 : Option (Grid 12) := box12112_24_gram995_run0Rows.map Grid.ofRows
private theorem box12112_24_gram995_run0_eq : (box12112_24_gram993_right.bind (run row12112Orientation.signs 32 0x8196619481939183816393829362643281326132927142514321869021304210321092868632513260324391907142514031869021304310321072839183718370639062763281325132603240212130)) = box12112_24_gram995_run0 := by decide +kernel

private def box12112_24_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram995_run0.bind (run row12112Orientation.signs 8 0x81966194819391838163938293626432))).map Grid.toRows)
private def box12112_24_gram995_run32 : Option (Grid 12) := box12112_24_gram995_run32Rows.map Grid.ofRows
private theorem box12112_24_gram995_run32_eq : (box12112_24_gram995_run0.bind (run row12112Orientation.signs 8 0x81966194819391838163938293626432)) = box12112_24_gram995_run32 := by decide +kernel

private theorem box12112_24_gram995_run : box12112_24_gram993_right.bind (run row12112Orientation.signs 40 0x8196619481939183816393829362643281326132927142514321869021304210321092868632513260324391907142514031869021304310321072839183718370639062763281325132603240212130) = box12112_24_gram995_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8196619481939183816393829362643281326132927142514321869021304210321092868632513260324391907142514031869021304310321072839183718370639062763281325132603240212130 box12112_24_gram995_run0_eq (box12112_24_gram995_run32_eq)

def box12112_24_gram995 : Tree 12 := .close 40 0x8196619481939183816393829362643281326132927142514321869021304210321092868632513260324391907142514031869021304310321072839183718370639062763281325132603240212130
private theorem box12112_24_gram995_checked : box12112_24_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram993_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram995_run (by decide +kernel)

def box12112_24_gram993 : Tree 12 := .split 0 0x0 2 3 (96954851883740) box12112_24_gram994 box12112_24_gram995
private theorem box12112_24_gram993_checked : box12112_24_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram991_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram993_run box12112_24_gram993_left_eq box12112_24_gram993_right_eq box12112_24_gram994_checked box12112_24_gram995_checked

def box12112_24_gram991 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-106133392324147) box12112_24_gram992 box12112_24_gram993
private theorem box12112_24_gram991_checked : box12112_24_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram985_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram991_run box12112_24_gram991_left_eq box12112_24_gram991_right_eq box12112_24_gram992_checked box12112_24_gram993_checked

def box12112_24_gram985 : Tree 12 := .split 3 0x927172838132 3 6 (31084252076401) box12112_24_gram986 box12112_24_gram991
private theorem box12112_24_gram985_checked : box12112_24_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram984_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram985_run box12112_24_gram985_left_eq box12112_24_gram985_right_eq box12112_24_gram986_checked box12112_24_gram991_checked

private def box12112_24_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram984_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_24_gram996_run0 : Option (Grid 12) := box12112_24_gram996_run0Rows.map Grid.ofRows
private theorem box12112_24_gram996_run0_eq : (box12112_24_gram984_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_24_gram996_run0 := by decide +kernel

private theorem box12112_24_gram996_run : box12112_24_gram984_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_24_gram996_run0 :=
  box12112_24_gram996_run0_eq

private def box12112_24_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram996_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram996_left : Option (Grid 12) := box12112_24_gram996_leftRows.map Grid.ofRows
private theorem box12112_24_gram996_left_eq : splitChild? row12112Orientation.signs box12112_24_gram996_run0 0 0 3 6 (31084252076401) false = box12112_24_gram996_left := by decide +kernel

private def box12112_24_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram996_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram996_right : Option (Grid 12) := box12112_24_gram996_rightRows.map Grid.ofRows
private theorem box12112_24_gram996_right_eq : splitChild? row12112Orientation.signs box12112_24_gram996_run0 0 0 3 6 (31084252076401) true = box12112_24_gram996_right := by decide +kernel

private def box12112_24_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram996_left.bind (run row12112Orientation.signs 4 0x7063936292717683))).map Grid.toRows)
private def box12112_24_gram997_run0 : Option (Grid 12) := box12112_24_gram997_run0Rows.map Grid.ofRows
private theorem box12112_24_gram997_run0_eq : (box12112_24_gram996_left.bind (run row12112Orientation.signs 4 0x7063936292717683)) = box12112_24_gram997_run0 := by decide +kernel

private theorem box12112_24_gram997_run : box12112_24_gram996_left.bind (run row12112Orientation.signs 4 0x7063936292717683) = box12112_24_gram997_run0 :=
  box12112_24_gram997_run0_eq

private def box12112_24_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram997_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram997_left : Option (Grid 12) := box12112_24_gram997_leftRows.map Grid.ofRows
private theorem box12112_24_gram997_left_eq : splitChild? row12112Orientation.signs box12112_24_gram997_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram997_left := by decide +kernel

private def box12112_24_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram997_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram997_right : Option (Grid 12) := box12112_24_gram997_rightRows.map Grid.ofRows
private theorem box12112_24_gram997_right_eq : splitChild? row12112Orientation.signs box12112_24_gram997_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram997_right := by decide +kernel

private def box12112_24_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram997_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132))).map Grid.toRows)
private def box12112_24_gram998_run0 : Option (Grid 12) := box12112_24_gram998_run0Rows.map Grid.ofRows
private theorem box12112_24_gram998_run0_eq : (box12112_24_gram997_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132)) = box12112_24_gram998_run0 := by decide +kernel

private theorem box12112_24_gram998_run : box12112_24_gram997_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132) = box12112_24_gram998_run0 :=
  box12112_24_gram998_run0_eq

private def box12112_24_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram998_run0 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram998_left : Option (Grid 12) := box12112_24_gram998_leftRows.map Grid.ofRows
private theorem box12112_24_gram998_left_eq : splitChild? row12112Orientation.signs box12112_24_gram998_run0 0 0 2 3 (96954851883740) false = box12112_24_gram998_left := by decide +kernel

private def box12112_24_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram998_run0 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram998_right : Option (Grid 12) := box12112_24_gram998_rightRows.map Grid.ofRows
private theorem box12112_24_gram998_right_eq : splitChild? row12112Orientation.signs box12112_24_gram998_run0 0 0 2 3 (96954851883740) true = box12112_24_gram998_right := by decide +kernel

private def box12112_24_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram998_left.bind (run row12112Orientation.signs 12 0x619464838453863243214310421086526532613240212130))).map Grid.toRows)
private def box12112_24_gram999_run0 : Option (Grid 12) := box12112_24_gram999_run0Rows.map Grid.ofRows
private theorem box12112_24_gram999_run0_eq : (box12112_24_gram998_left.bind (run row12112Orientation.signs 12 0x619464838453863243214310421086526532613240212130)) = box12112_24_gram999_run0 := by decide +kernel

private theorem box12112_24_gram999_run : box12112_24_gram998_left.bind (run row12112Orientation.signs 12 0x619464838453863243214310421086526532613240212130) = box12112_24_gram999_run0 :=
  box12112_24_gram999_run0_eq

def box12112_24_gram999 : Tree 12 := .close 12 0x619464838453863243214310421086526532613240212130
private theorem box12112_24_gram999_checked : box12112_24_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram998_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram999_run (by decide +kernel)

private def box12112_24_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram998_right.bind (run row12112Orientation.signs 19 0x6321213061946483845386326132432186905320431042103210508290628032603240212130))).map Grid.toRows)
private def box12112_24_gram1000_run0 : Option (Grid 12) := box12112_24_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1000_run0_eq : (box12112_24_gram998_right.bind (run row12112Orientation.signs 19 0x6321213061946483845386326132432186905320431042103210508290628032603240212130)) = box12112_24_gram1000_run0 := by decide +kernel

private theorem box12112_24_gram1000_run : box12112_24_gram998_right.bind (run row12112Orientation.signs 19 0x6321213061946483845386326132432186905320431042103210508290628032603240212130) = box12112_24_gram1000_run0 :=
  box12112_24_gram1000_run0_eq

def box12112_24_gram1000 : Tree 12 := .close 19 0x6321213061946483845386326132432186905320431042103210508290628032603240212130
private theorem box12112_24_gram1000_checked : box12112_24_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram998_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1000_run (by decide +kernel)

def box12112_24_gram998 : Tree 12 := .split 8 0x90719183936290629271728391838132 2 3 (96954851883740) box12112_24_gram999 box12112_24_gram1000
private theorem box12112_24_gram998_checked : box12112_24_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram997_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram998_run box12112_24_gram998_left_eq box12112_24_gram998_right_eq box12112_24_gram999_checked box12112_24_gram1000_checked

private def box12112_24_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram997_right.bind (run row12112Orientation.signs 20 0x10434362643242814081425184314321431054966532957175214021428572837183538251828132))).map Grid.toRows)
private def box12112_24_gram1001_run0 : Option (Grid 12) := box12112_24_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1001_run0_eq : (box12112_24_gram997_right.bind (run row12112Orientation.signs 20 0x10434362643242814081425184314321431054966532957175214021428572837183538251828132)) = box12112_24_gram1001_run0 := by decide +kernel

private theorem box12112_24_gram1001_run : box12112_24_gram997_right.bind (run row12112Orientation.signs 20 0x10434362643242814081425184314321431054966532957175214021428572837183538251828132) = box12112_24_gram1001_run0 :=
  box12112_24_gram1001_run0_eq

def box12112_24_gram1001 : Tree 12 := .close 20 0x10434362643242814081425184314321431054966532957175214021428572837183538251828132
private theorem box12112_24_gram1001_checked : box12112_24_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram997_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1001_run (by decide +kernel)

def box12112_24_gram997 : Tree 12 := .split 4 0x7063936292717683 2 8 (-83406183512807) box12112_24_gram998 box12112_24_gram1001
private theorem box12112_24_gram997_checked : box12112_24_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram996_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram997_run box12112_24_gram997_left_eq box12112_24_gram997_right_eq box12112_24_gram998_checked box12112_24_gram1001_checked

private def box12112_24_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram996_right.bind (run row12112Orientation.signs 4 0x7063936292717683))).map Grid.toRows)
private def box12112_24_gram1002_run0 : Option (Grid 12) := box12112_24_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1002_run0_eq : (box12112_24_gram996_right.bind (run row12112Orientation.signs 4 0x7063936292717683)) = box12112_24_gram1002_run0 := by decide +kernel

private theorem box12112_24_gram1002_run : box12112_24_gram996_right.bind (run row12112Orientation.signs 4 0x7063936292717683) = box12112_24_gram1002_run0 :=
  box12112_24_gram1002_run0_eq

private def box12112_24_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1002_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram1002_left : Option (Grid 12) := box12112_24_gram1002_leftRows.map Grid.ofRows
private theorem box12112_24_gram1002_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1002_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram1002_left := by decide +kernel

private def box12112_24_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1002_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram1002_right : Option (Grid 12) := box12112_24_gram1002_rightRows.map Grid.ofRows
private theorem box12112_24_gram1002_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1002_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram1002_right := by decide +kernel

private def box12112_24_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1002_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132))).map Grid.toRows)
private def box12112_24_gram1003_run0 : Option (Grid 12) := box12112_24_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1003_run0_eq : (box12112_24_gram1002_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132)) = box12112_24_gram1003_run0 := by decide +kernel

private theorem box12112_24_gram1003_run : box12112_24_gram1002_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132) = box12112_24_gram1003_run0 :=
  box12112_24_gram1003_run0_eq

private def box12112_24_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1003_run0 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram1003_left : Option (Grid 12) := box12112_24_gram1003_leftRows.map Grid.ofRows
private theorem box12112_24_gram1003_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1003_run0 0 0 2 3 (96954851883740) false = box12112_24_gram1003_left := by decide +kernel

private def box12112_24_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1003_run0 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram1003_right : Option (Grid 12) := box12112_24_gram1003_rightRows.map Grid.ofRows
private theorem box12112_24_gram1003_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1003_run0 0 0 2 3 (96954851883740) true = box12112_24_gram1003_right := by decide +kernel

private def box12112_24_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1003_left.bind (run row12112Orientation.signs 22 0x8064806340638453863264814081546184314321862043104210538251826532813261328032603240212130))).map Grid.toRows)
private def box12112_24_gram1004_run0 : Option (Grid 12) := box12112_24_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1004_run0_eq : (box12112_24_gram1003_left.bind (run row12112Orientation.signs 22 0x8064806340638453863264814081546184314321862043104210538251826532813261328032603240212130)) = box12112_24_gram1004_run0 := by decide +kernel

private theorem box12112_24_gram1004_run : box12112_24_gram1003_left.bind (run row12112Orientation.signs 22 0x8064806340638453863264814081546184314321862043104210538251826532813261328032603240212130) = box12112_24_gram1004_run0 :=
  box12112_24_gram1004_run0_eq

def box12112_24_gram1004 : Tree 12 := .close 22 0x8064806340638453863264814081546184314321862043104210538251826532813261328032603240212130
private theorem box12112_24_gram1004_checked : box12112_24_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1003_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1004_run (by decide +kernel)

private def box12112_24_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1003_right.bind (run row12112Orientation.signs 18 0x864184216430423084538632813261324031432186904310321090628032603240212130))).map Grid.toRows)
private def box12112_24_gram1005_run0 : Option (Grid 12) := box12112_24_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1005_run0_eq : (box12112_24_gram1003_right.bind (run row12112Orientation.signs 18 0x864184216430423084538632813261324031432186904310321090628032603240212130)) = box12112_24_gram1005_run0 := by decide +kernel

private theorem box12112_24_gram1005_run : box12112_24_gram1003_right.bind (run row12112Orientation.signs 18 0x864184216430423084538632813261324031432186904310321090628032603240212130) = box12112_24_gram1005_run0 :=
  box12112_24_gram1005_run0_eq

def box12112_24_gram1005 : Tree 12 := .close 18 0x864184216430423084538632813261324031432186904310321090628032603240212130
private theorem box12112_24_gram1005_checked : box12112_24_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1003_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1005_run (by decide +kernel)

def box12112_24_gram1003 : Tree 12 := .split 8 0x90719183936290629271728391838132 2 3 (96954851883740) box12112_24_gram1004 box12112_24_gram1005
private theorem box12112_24_gram1003_checked : box12112_24_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1002_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1003_run box12112_24_gram1003_left_eq box12112_24_gram1003_right_eq box12112_24_gram1004_checked box12112_24_gram1005_checked

private def box12112_24_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1002_right.bind (run row12112Orientation.signs 23 0x10434082436284526432428140814251843143214310549665329571752140214285728371835382518281328032))).map Grid.toRows)
private def box12112_24_gram1006_run0 : Option (Grid 12) := box12112_24_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1006_run0_eq : (box12112_24_gram1002_right.bind (run row12112Orientation.signs 23 0x10434082436284526432428140814251843143214310549665329571752140214285728371835382518281328032)) = box12112_24_gram1006_run0 := by decide +kernel

private theorem box12112_24_gram1006_run : box12112_24_gram1002_right.bind (run row12112Orientation.signs 23 0x10434082436284526432428140814251843143214310549665329571752140214285728371835382518281328032) = box12112_24_gram1006_run0 :=
  box12112_24_gram1006_run0_eq

def box12112_24_gram1006 : Tree 12 := .close 23 0x10434082436284526432428140814251843143214310549665329571752140214285728371835382518281328032
private theorem box12112_24_gram1006_checked : box12112_24_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1002_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1006_run (by decide +kernel)

def box12112_24_gram1002 : Tree 12 := .split 4 0x7063936292717683 2 8 (-83406183512807) box12112_24_gram1003 box12112_24_gram1006
private theorem box12112_24_gram1002_checked : box12112_24_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram996_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1002_run box12112_24_gram1002_left_eq box12112_24_gram1002_right_eq box12112_24_gram1003_checked box12112_24_gram1006_checked

def box12112_24_gram996 : Tree 12 := .split 1 0x4285 3 6 (31084252076401) box12112_24_gram997 box12112_24_gram1002
private theorem box12112_24_gram996_checked : box12112_24_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram984_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram996_run box12112_24_gram996_left_eq box12112_24_gram996_right_eq box12112_24_gram997_checked box12112_24_gram1002_checked

def box12112_24_gram984 : Tree 12 := .split 0 0x0 2 8 (-94769787918477) box12112_24_gram985 box12112_24_gram996
private theorem box12112_24_gram984_checked : box12112_24_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram983_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram984_run box12112_24_gram984_left_eq box12112_24_gram984_right_eq box12112_24_gram985_checked box12112_24_gram996_checked

private def box12112_24_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram983_right.bind (run row12112Orientation.signs 4 0x9163936292716132))).map Grid.toRows)
private def box12112_24_gram1007_run0 : Option (Grid 12) := box12112_24_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1007_run0_eq : (box12112_24_gram983_right.bind (run row12112Orientation.signs 4 0x9163936292716132)) = box12112_24_gram1007_run0 := by decide +kernel

private theorem box12112_24_gram1007_run : box12112_24_gram983_right.bind (run row12112Orientation.signs 4 0x9163936292716132) = box12112_24_gram1007_run0 :=
  box12112_24_gram1007_run0_eq

private def box12112_24_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1007_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram1007_left : Option (Grid 12) := box12112_24_gram1007_leftRows.map Grid.ofRows
private theorem box12112_24_gram1007_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1007_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram1007_left := by decide +kernel

private def box12112_24_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1007_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram1007_right : Option (Grid 12) := box12112_24_gram1007_rightRows.map Grid.ofRows
private theorem box12112_24_gram1007_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1007_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram1007_right := by decide +kernel

private def box12112_24_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1007_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_24_gram1008_run0 : Option (Grid 12) := box12112_24_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1008_run0_eq : (box12112_24_gram1007_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_24_gram1008_run0 := by decide +kernel

private theorem box12112_24_gram1008_run : box12112_24_gram1007_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_24_gram1008_run0 :=
  box12112_24_gram1008_run0_eq

private def box12112_24_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1008_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram1008_left : Option (Grid 12) := box12112_24_gram1008_leftRows.map Grid.ofRows
private theorem box12112_24_gram1008_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1008_run0 0 0 3 6 (54727129396237) false = box12112_24_gram1008_left := by decide +kernel

private def box12112_24_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1008_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram1008_right : Option (Grid 12) := box12112_24_gram1008_rightRows.map Grid.ofRows
private theorem box12112_24_gram1008_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1008_run0 0 0 3 6 (54727129396237) true = box12112_24_gram1008_right := by decide +kernel

private def box12112_24_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1008_left.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_24_gram1009_run0 : Option (Grid 12) := box12112_24_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1009_run0_eq : (box12112_24_gram1008_left.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_24_gram1009_run0 := by decide +kernel

private theorem box12112_24_gram1009_run : box12112_24_gram1008_left.bind (run row12112Orientation.signs 2 0x93626132) = box12112_24_gram1009_run0 :=
  box12112_24_gram1009_run0_eq

private def box12112_24_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1009_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram1009_left : Option (Grid 12) := box12112_24_gram1009_leftRows.map Grid.ofRows
private theorem box12112_24_gram1009_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1009_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram1009_left := by decide +kernel

private def box12112_24_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1009_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram1009_right : Option (Grid 12) := box12112_24_gram1009_rightRows.map Grid.ofRows
private theorem box12112_24_gram1009_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1009_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram1009_right := by decide +kernel

private def box12112_24_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1009_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_24_gram1010_run0 : Option (Grid 12) := box12112_24_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1010_run0_eq : (box12112_24_gram1009_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_24_gram1010_run0 := by decide +kernel

private theorem box12112_24_gram1010_run : box12112_24_gram1009_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_24_gram1010_run0 :=
  box12112_24_gram1010_run0_eq

def box12112_24_gram1010 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_24_gram1010_checked : box12112_24_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1009_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1010_run (by decide +kernel)

private theorem box12112_24_gram1011_run : box12112_24_gram1009_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1009_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1009_right

private def box12112_24_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1009_right 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram1011_left : Option (Grid 12) := box12112_24_gram1011_leftRows.map Grid.ofRows
private theorem box12112_24_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1009_right 0 0 2 3 (96954851883740) false = box12112_24_gram1011_left := by decide +kernel

private def box12112_24_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1009_right 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram1011_right : Option (Grid 12) := box12112_24_gram1011_rightRows.map Grid.ofRows
private theorem box12112_24_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1009_right 0 0 2 3 (96954851883740) true = box12112_24_gram1011_right := by decide +kernel

private def box12112_24_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1011_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132))).map Grid.toRows)
private def box12112_24_gram1012_run0 : Option (Grid 12) := box12112_24_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1012_run0_eq : (box12112_24_gram1011_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132)) = box12112_24_gram1012_run0 := by decide +kernel

private theorem box12112_24_gram1012_run : box12112_24_gram1011_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132) = box12112_24_gram1012_run0 :=
  box12112_24_gram1012_run0_eq

def box12112_24_gram1012 : Tree 12 := .close 8 0x61946430403143214391918393628132
private theorem box12112_24_gram1012_checked : box12112_24_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1011_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1012_run (by decide +kernel)

private def box12112_24_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1011_right.bind (run row12112Orientation.signs 17 0x91646132643021304310321040634031432142104391425191838132513260322130))).map Grid.toRows)
private def box12112_24_gram1013_run0 : Option (Grid 12) := box12112_24_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1013_run0_eq : (box12112_24_gram1011_right.bind (run row12112Orientation.signs 17 0x91646132643021304310321040634031432142104391425191838132513260322130)) = box12112_24_gram1013_run0 := by decide +kernel

private theorem box12112_24_gram1013_run : box12112_24_gram1011_right.bind (run row12112Orientation.signs 17 0x91646132643021304310321040634031432142104391425191838132513260322130) = box12112_24_gram1013_run0 :=
  box12112_24_gram1013_run0_eq

def box12112_24_gram1013 : Tree 12 := .close 17 0x91646132643021304310321040634031432142104391425191838132513260322130
private theorem box12112_24_gram1013_checked : box12112_24_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1011_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1013_run (by decide +kernel)

def box12112_24_gram1011 : Tree 12 := .split 0 0x0 2 3 (96954851883740) box12112_24_gram1012 box12112_24_gram1013
private theorem box12112_24_gram1011_checked : box12112_24_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1009_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1011_run box12112_24_gram1011_left_eq box12112_24_gram1011_right_eq box12112_24_gram1012_checked box12112_24_gram1013_checked

def box12112_24_gram1009 : Tree 12 := .split 2 0x93626132 2 8 (-106133392324147) box12112_24_gram1010 box12112_24_gram1011
private theorem box12112_24_gram1009_checked : box12112_24_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1008_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1009_run box12112_24_gram1009_left_eq box12112_24_gram1009_right_eq box12112_24_gram1010_checked box12112_24_gram1011_checked

private def box12112_24_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1008_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032))).map Grid.toRows)
private def box12112_24_gram1014_run0 : Option (Grid 12) := box12112_24_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1014_run0_eq : (box12112_24_gram1008_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032)) = box12112_24_gram1014_run0 := by decide +kernel

private theorem box12112_24_gram1014_run : box12112_24_gram1008_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032) = box12112_24_gram1014_run0 :=
  box12112_24_gram1014_run0_eq

private def box12112_24_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1014_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram1014_left : Option (Grid 12) := box12112_24_gram1014_leftRows.map Grid.ofRows
private theorem box12112_24_gram1014_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1014_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram1014_left := by decide +kernel

private def box12112_24_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1014_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram1014_right : Option (Grid 12) := box12112_24_gram1014_rightRows.map Grid.ofRows
private theorem box12112_24_gram1014_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1014_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram1014_right := by decide +kernel

private def box12112_24_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1014_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132))).map Grid.toRows)
private def box12112_24_gram1015_run0 : Option (Grid 12) := box12112_24_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1015_run0_eq : (box12112_24_gram1014_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132)) = box12112_24_gram1015_run0 := by decide +kernel

private theorem box12112_24_gram1015_run : box12112_24_gram1014_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132) = box12112_24_gram1015_run0 :=
  box12112_24_gram1015_run0_eq

def box12112_24_gram1015 : Tree 12 := .close 8 0x61946430406340314321439191838132
private theorem box12112_24_gram1015_checked : box12112_24_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1014_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1015_run (by decide +kernel)

private theorem box12112_24_gram1016_run : box12112_24_gram1014_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1014_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1014_right

private def box12112_24_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1014_right 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram1016_left : Option (Grid 12) := box12112_24_gram1016_leftRows.map Grid.ofRows
private theorem box12112_24_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1014_right 0 0 2 3 (96954851883740) false = box12112_24_gram1016_left := by decide +kernel

private def box12112_24_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1014_right 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram1016_right : Option (Grid 12) := box12112_24_gram1016_rightRows.map Grid.ofRows
private theorem box12112_24_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1014_right 0 0 2 3 (96954851883740) true = box12112_24_gram1016_right := by decide +kernel

private def box12112_24_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1016_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132))).map Grid.toRows)
private def box12112_24_gram1017_run0 : Option (Grid 12) := box12112_24_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1017_run0_eq : (box12112_24_gram1016_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132)) = box12112_24_gram1017_run0 := by decide +kernel

private theorem box12112_24_gram1017_run : box12112_24_gram1016_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132) = box12112_24_gram1017_run0 :=
  box12112_24_gram1017_run0_eq

def box12112_24_gram1017 : Tree 12 := .close 7 0x6194643040314321439191626132
private theorem box12112_24_gram1017_checked : box12112_24_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1016_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1017_run (by decide +kernel)

private def box12112_24_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1016_right.bind (run row12112Orientation.signs 11 0x61946430403143214021213043103210425340212130))).map Grid.toRows)
private def box12112_24_gram1018_run0 : Option (Grid 12) := box12112_24_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1018_run0_eq : (box12112_24_gram1016_right.bind (run row12112Orientation.signs 11 0x61946430403143214021213043103210425340212130)) = box12112_24_gram1018_run0 := by decide +kernel

private theorem box12112_24_gram1018_run : box12112_24_gram1016_right.bind (run row12112Orientation.signs 11 0x61946430403143214021213043103210425340212130) = box12112_24_gram1018_run0 :=
  box12112_24_gram1018_run0_eq

def box12112_24_gram1018 : Tree 12 := .close 11 0x61946430403143214021213043103210425340212130
private theorem box12112_24_gram1018_checked : box12112_24_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1016_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1018_run (by decide +kernel)

def box12112_24_gram1016 : Tree 12 := .split 0 0x0 2 3 (96954851883740) box12112_24_gram1017 box12112_24_gram1018
private theorem box12112_24_gram1016_checked : box12112_24_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1014_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1016_run box12112_24_gram1016_left_eq box12112_24_gram1016_right_eq box12112_24_gram1017_checked box12112_24_gram1018_checked

def box12112_24_gram1014 : Tree 12 := .split 8 0x42104031439193629271916261326032 2 8 (-106133392324147) box12112_24_gram1015 box12112_24_gram1016
private theorem box12112_24_gram1014_checked : box12112_24_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1008_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1014_run box12112_24_gram1014_left_eq box12112_24_gram1014_right_eq box12112_24_gram1015_checked box12112_24_gram1016_checked

def box12112_24_gram1008 : Tree 12 := .split 2 0x92717283 3 6 (54727129396237) box12112_24_gram1009 box12112_24_gram1014
private theorem box12112_24_gram1008_checked : box12112_24_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1007_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1008_run box12112_24_gram1008_left_eq box12112_24_gram1008_right_eq box12112_24_gram1009_checked box12112_24_gram1014_checked

private def box12112_24_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1007_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_24_gram1019_run0 : Option (Grid 12) := box12112_24_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1019_run0_eq : (box12112_24_gram1007_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_24_gram1019_run0 := by decide +kernel

private theorem box12112_24_gram1019_run : box12112_24_gram1007_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_24_gram1019_run0 :=
  box12112_24_gram1019_run0_eq

private def box12112_24_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1019_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram1019_left : Option (Grid 12) := box12112_24_gram1019_leftRows.map Grid.ofRows
private theorem box12112_24_gram1019_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1019_run0 0 0 3 6 (54727129396237) false = box12112_24_gram1019_left := by decide +kernel

private def box12112_24_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1019_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram1019_right : Option (Grid 12) := box12112_24_gram1019_rightRows.map Grid.ofRows
private theorem box12112_24_gram1019_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1019_run0 0 0 3 6 (54727129396237) true = box12112_24_gram1019_right := by decide +kernel

private def box12112_24_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1019_left.bind (run row12112Orientation.signs 8 0x90717063916290629271768391636132))).map Grid.toRows)
private def box12112_24_gram1020_run0 : Option (Grid 12) := box12112_24_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1020_run0_eq : (box12112_24_gram1019_left.bind (run row12112Orientation.signs 8 0x90717063916290629271768391636132)) = box12112_24_gram1020_run0 := by decide +kernel

private theorem box12112_24_gram1020_run : box12112_24_gram1019_left.bind (run row12112Orientation.signs 8 0x90717063916290629271768391636132) = box12112_24_gram1020_run0 :=
  box12112_24_gram1020_run0_eq

private def box12112_24_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1020_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram1020_left : Option (Grid 12) := box12112_24_gram1020_leftRows.map Grid.ofRows
private theorem box12112_24_gram1020_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1020_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram1020_left := by decide +kernel

private def box12112_24_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1020_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram1020_right : Option (Grid 12) := box12112_24_gram1020_rightRows.map Grid.ofRows
private theorem box12112_24_gram1020_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1020_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram1020_right := by decide +kernel

private theorem box12112_24_gram1021_run : box12112_24_gram1020_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1020_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1020_left

private def box12112_24_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1020_left 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram1021_left : Option (Grid 12) := box12112_24_gram1021_leftRows.map Grid.ofRows
private theorem box12112_24_gram1021_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1020_left 0 0 2 3 (96954851883740) false = box12112_24_gram1021_left := by decide +kernel

private def box12112_24_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1020_left 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram1021_right : Option (Grid 12) := box12112_24_gram1021_rightRows.map Grid.ofRows
private theorem box12112_24_gram1021_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1020_left 0 0 2 3 (96954851883740) true = box12112_24_gram1021_right := by decide +kernel

private def box12112_24_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1021_left.bind (run row12112Orientation.signs 21 0x806484638063845386326481408154618431862165214321431053825182813261325132603240212130))).map Grid.toRows)
private def box12112_24_gram1022_run0 : Option (Grid 12) := box12112_24_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1022_run0_eq : (box12112_24_gram1021_left.bind (run row12112Orientation.signs 21 0x806484638063845386326481408154618431862165214321431053825182813261325132603240212130)) = box12112_24_gram1022_run0 := by decide +kernel

private theorem box12112_24_gram1022_run : box12112_24_gram1021_left.bind (run row12112Orientation.signs 21 0x806484638063845386326481408154618431862165214321431053825182813261325132603240212130) = box12112_24_gram1022_run0 :=
  box12112_24_gram1022_run0_eq

def box12112_24_gram1022 : Tree 12 := .close 21 0x806484638063845386326481408154618431862165214321431053825182813261325132603240212130
private theorem box12112_24_gram1022_checked : box12112_24_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1021_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1022_run (by decide +kernel)

private def box12112_24_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1021_right.bind (run row12112Orientation.signs 18 0x864184216430423084538632813261324031432186904310321090628032603240212130))).map Grid.toRows)
private def box12112_24_gram1023_run0 : Option (Grid 12) := box12112_24_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1023_run0_eq : (box12112_24_gram1021_right.bind (run row12112Orientation.signs 18 0x864184216430423084538632813261324031432186904310321090628032603240212130)) = box12112_24_gram1023_run0 := by decide +kernel

private theorem box12112_24_gram1023_run : box12112_24_gram1021_right.bind (run row12112Orientation.signs 18 0x864184216430423084538632813261324031432186904310321090628032603240212130) = box12112_24_gram1023_run0 :=
  box12112_24_gram1023_run0_eq

def box12112_24_gram1023 : Tree 12 := .close 18 0x864184216430423084538632813261324031432186904310321090628032603240212130
private theorem box12112_24_gram1023_checked : box12112_24_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1021_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1023_run (by decide +kernel)

def box12112_24_gram1021 : Tree 12 := .split 0 0x0 2 3 (96954851883740) box12112_24_gram1022 box12112_24_gram1023
private theorem box12112_24_gram1021_checked : box12112_24_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1020_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1021_run box12112_24_gram1021_left_eq box12112_24_gram1021_right_eq box12112_24_gram1022_checked box12112_24_gram1023_checked

private def box12112_24_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1020_right.bind (run row12112Orientation.signs 23 0x42818471846174516451743175214321431054969586718381636582618286328621402142857283518286528132))).map Grid.toRows)
private def box12112_24_gram1024_run0 : Option (Grid 12) := box12112_24_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1024_run0_eq : (box12112_24_gram1020_right.bind (run row12112Orientation.signs 23 0x42818471846174516451743175214321431054969586718381636582618286328621402142857283518286528132)) = box12112_24_gram1024_run0 := by decide +kernel

private theorem box12112_24_gram1024_run : box12112_24_gram1020_right.bind (run row12112Orientation.signs 23 0x42818471846174516451743175214321431054969586718381636582618286328621402142857283518286528132) = box12112_24_gram1024_run0 :=
  box12112_24_gram1024_run0_eq

def box12112_24_gram1024 : Tree 12 := .close 23 0x42818471846174516451743175214321431054969586718381636582618286328621402142857283518286528132
private theorem box12112_24_gram1024_checked : box12112_24_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1020_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1024_run (by decide +kernel)

def box12112_24_gram1020 : Tree 12 := .split 8 0x90717063916290629271768391636132 2 8 (-83406183512807) box12112_24_gram1021 box12112_24_gram1024
private theorem box12112_24_gram1020_checked : box12112_24_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1019_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1020_run box12112_24_gram1020_left_eq box12112_24_gram1020_right_eq box12112_24_gram1021_checked box12112_24_gram1024_checked

private def box12112_24_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1019_right.bind (run row12112Orientation.signs 11 0x42104031439193629271726391629271768365326132))).map Grid.toRows)
private def box12112_24_gram1025_run0 : Option (Grid 12) := box12112_24_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1025_run0_eq : (box12112_24_gram1019_right.bind (run row12112Orientation.signs 11 0x42104031439193629271726391629271768365326132)) = box12112_24_gram1025_run0 := by decide +kernel

private theorem box12112_24_gram1025_run : box12112_24_gram1019_right.bind (run row12112Orientation.signs 11 0x42104031439193629271726391629271768365326132) = box12112_24_gram1025_run0 :=
  box12112_24_gram1025_run0_eq

private def box12112_24_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1025_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram1025_left : Option (Grid 12) := box12112_24_gram1025_leftRows.map Grid.ofRows
private theorem box12112_24_gram1025_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1025_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram1025_left := by decide +kernel

private def box12112_24_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1025_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram1025_right : Option (Grid 12) := box12112_24_gram1025_rightRows.map Grid.ofRows
private theorem box12112_24_gram1025_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1025_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram1025_right := by decide +kernel

private theorem box12112_24_gram1026_run : box12112_24_gram1025_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1025_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1025_left

private def box12112_24_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1025_left 0 0 2 3 (96954851883740) false).map Grid.toRows)
private def box12112_24_gram1026_left : Option (Grid 12) := box12112_24_gram1026_leftRows.map Grid.ofRows
private theorem box12112_24_gram1026_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1025_left 0 0 2 3 (96954851883740) false = box12112_24_gram1026_left := by decide +kernel

private def box12112_24_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1025_left 0 0 2 3 (96954851883740) true).map Grid.toRows)
private def box12112_24_gram1026_right : Option (Grid 12) := box12112_24_gram1026_rightRows.map Grid.ofRows
private theorem box12112_24_gram1026_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1025_left 0 0 2 3 (96954851883740) true = box12112_24_gram1026_right := by decide +kernel

private def box12112_24_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1026_left.bind (run row12112Orientation.signs 15 0x543243814281846186418431862143214310421081638132613240212130))).map Grid.toRows)
private def box12112_24_gram1027_run0 : Option (Grid 12) := box12112_24_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1027_run0_eq : (box12112_24_gram1026_left.bind (run row12112Orientation.signs 15 0x543243814281846186418431862143214310421081638132613240212130)) = box12112_24_gram1027_run0 := by decide +kernel

private theorem box12112_24_gram1027_run : box12112_24_gram1026_left.bind (run row12112Orientation.signs 15 0x543243814281846186418431862143214310421081638132613240212130) = box12112_24_gram1027_run0 :=
  box12112_24_gram1027_run0_eq

def box12112_24_gram1027 : Tree 12 := .close 15 0x543243814281846186418431862143214310421081638132613240212130
private theorem box12112_24_gram1027_checked : box12112_24_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1026_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1027_run (by decide +kernel)

private def box12112_24_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1026_right.bind (run row12112Orientation.signs 17 0x86418421643042308453863281326132403143218620431032108032603240212130))).map Grid.toRows)
private def box12112_24_gram1028_run0 : Option (Grid 12) := box12112_24_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1028_run0_eq : (box12112_24_gram1026_right.bind (run row12112Orientation.signs 17 0x86418421643042308453863281326132403143218620431032108032603240212130)) = box12112_24_gram1028_run0 := by decide +kernel

private theorem box12112_24_gram1028_run : box12112_24_gram1026_right.bind (run row12112Orientation.signs 17 0x86418421643042308453863281326132403143218620431032108032603240212130) = box12112_24_gram1028_run0 :=
  box12112_24_gram1028_run0_eq

def box12112_24_gram1028 : Tree 12 := .close 17 0x86418421643042308453863281326132403143218620431032108032603240212130
private theorem box12112_24_gram1028_checked : box12112_24_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1026_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1028_run (by decide +kernel)

def box12112_24_gram1026 : Tree 12 := .split 0 0x0 2 3 (96954851883740) box12112_24_gram1027 box12112_24_gram1028
private theorem box12112_24_gram1026_checked : box12112_24_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1025_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1026_run box12112_24_gram1026_left_eq box12112_24_gram1026_right_eq box12112_24_gram1027_checked box12112_24_gram1028_checked

private def box12112_24_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1025_right.bind (run row12112Orientation.signs 15 0x847184618621742174204285728371837263816370636382618286528132))).map Grid.toRows)
private def box12112_24_gram1029_run0 : Option (Grid 12) := box12112_24_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1029_run0_eq : (box12112_24_gram1025_right.bind (run row12112Orientation.signs 15 0x847184618621742174204285728371837263816370636382618286528132)) = box12112_24_gram1029_run0 := by decide +kernel

private theorem box12112_24_gram1029_run : box12112_24_gram1025_right.bind (run row12112Orientation.signs 15 0x847184618621742174204285728371837263816370636382618286528132) = box12112_24_gram1029_run0 :=
  box12112_24_gram1029_run0_eq

def box12112_24_gram1029 : Tree 12 := .close 15 0x847184618621742174204285728371837263816370636382618286528132
private theorem box12112_24_gram1029_checked : box12112_24_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1025_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1029_run (by decide +kernel)

def box12112_24_gram1025 : Tree 12 := .split 11 0x42104031439193629271726391629271768365326132 2 8 (-83406183512807) box12112_24_gram1026 box12112_24_gram1029
private theorem box12112_24_gram1025_checked : box12112_24_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1019_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1025_run box12112_24_gram1025_left_eq box12112_24_gram1025_right_eq box12112_24_gram1026_checked box12112_24_gram1029_checked

def box12112_24_gram1019 : Tree 12 := .split 1 0x4285 3 6 (54727129396237) box12112_24_gram1020 box12112_24_gram1025
private theorem box12112_24_gram1019_checked : box12112_24_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1007_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1019_run box12112_24_gram1019_left_eq box12112_24_gram1019_right_eq box12112_24_gram1020_checked box12112_24_gram1025_checked

def box12112_24_gram1007 : Tree 12 := .split 4 0x9163936292716132 2 8 (-94769787918477) box12112_24_gram1008 box12112_24_gram1019
private theorem box12112_24_gram1007_checked : box12112_24_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram983_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1007_run box12112_24_gram1007_left_eq box12112_24_gram1007_right_eq box12112_24_gram1008_checked box12112_24_gram1019_checked

def box12112_24_gram983 : Tree 12 := .split 1 0x7283 3 6 (42905690736319) box12112_24_gram984 box12112_24_gram1007
private theorem box12112_24_gram983_checked : box12112_24_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram982_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram983_run box12112_24_gram983_left_eq box12112_24_gram983_right_eq box12112_24_gram984_checked box12112_24_gram1007_checked

private def box12112_24_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram982_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132))).map Grid.toRows)
private def box12112_24_gram1030_run0 : Option (Grid 12) := box12112_24_gram1030_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1030_run0_eq : (box12112_24_gram982_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132)) = box12112_24_gram1030_run0 := by decide +kernel

private theorem box12112_24_gram1030_run : box12112_24_gram982_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132) = box12112_24_gram1030_run0 :=
  box12112_24_gram1030_run0_eq

def box12112_24_gram1030 : Tree 12 := .close 8 0x84318421432142858163618286528132
private theorem box12112_24_gram1030_checked : box12112_24_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram982_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1030_run (by decide +kernel)

def box12112_24_gram982 : Tree 12 := .split 6 0x425151325120506365326032 2 8 (-72042579107137) box12112_24_gram983 box12112_24_gram1030
private theorem box12112_24_gram982_checked : box12112_24_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram981_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram982_run box12112_24_gram982_left_eq box12112_24_gram982_right_eq box12112_24_gram983_checked box12112_24_gram1030_checked

private def box12112_24_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram981_right.bind (run row12112Orientation.signs 4 0x8673763261326032))).map Grid.toRows)
private def box12112_24_gram1031_run0 : Option (Grid 12) := box12112_24_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1031_run0_eq : (box12112_24_gram981_right.bind (run row12112Orientation.signs 4 0x8673763261326032)) = box12112_24_gram1031_run0 := by decide +kernel

private theorem box12112_24_gram1031_run : box12112_24_gram981_right.bind (run row12112Orientation.signs 4 0x8673763261326032) = box12112_24_gram1031_run0 :=
  box12112_24_gram1031_run0_eq

private def box12112_24_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1031_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
private def box12112_24_gram1031_left : Option (Grid 12) := box12112_24_gram1031_leftRows.map Grid.ofRows
private theorem box12112_24_gram1031_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1031_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram1031_left := by decide +kernel

private def box12112_24_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1031_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
private def box12112_24_gram1031_right : Option (Grid 12) := box12112_24_gram1031_rightRows.map Grid.ofRows
private theorem box12112_24_gram1031_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1031_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram1031_right := by decide +kernel

private def box12112_24_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1031_left.bind (run row12112Orientation.signs 5 0x42515132516265326582))).map Grid.toRows)
private def box12112_24_gram1032_run0 : Option (Grid 12) := box12112_24_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1032_run0_eq : (box12112_24_gram1031_left.bind (run row12112Orientation.signs 5 0x42515132516265326582)) = box12112_24_gram1032_run0 := by decide +kernel

private theorem box12112_24_gram1032_run : box12112_24_gram1031_left.bind (run row12112Orientation.signs 5 0x42515132516265326582) = box12112_24_gram1032_run0 :=
  box12112_24_gram1032_run0_eq

private def box12112_24_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1032_run0 0 0 3 6 (90191445375991) false).map Grid.toRows)
private def box12112_24_gram1032_left : Option (Grid 12) := box12112_24_gram1032_leftRows.map Grid.ofRows
private theorem box12112_24_gram1032_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1032_run0 0 0 3 6 (90191445375991) false = box12112_24_gram1032_left := by decide +kernel

private def box12112_24_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1032_run0 0 0 3 6 (90191445375991) true).map Grid.toRows)
private def box12112_24_gram1032_right : Option (Grid 12) := box12112_24_gram1032_rightRows.map Grid.ofRows
private theorem box12112_24_gram1032_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1032_run0 0 0 3 6 (90191445375991) true = box12112_24_gram1032_right := by decide +kernel

private def box12112_24_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1032_left.bind (run row12112Orientation.signs 15 0x421040314391936292719162927172637063b16076839163b06361326032))).map Grid.toRows)
private def box12112_24_gram1033_run0 : Option (Grid 12) := box12112_24_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1033_run0_eq : (box12112_24_gram1032_left.bind (run row12112Orientation.signs 15 0x421040314391936292719162927172637063b16076839163b06361326032)) = box12112_24_gram1033_run0 := by decide +kernel

private theorem box12112_24_gram1033_run : box12112_24_gram1032_left.bind (run row12112Orientation.signs 15 0x421040314391936292719162927172637063b16076839163b06361326032) = box12112_24_gram1033_run0 :=
  box12112_24_gram1033_run0_eq

private def box12112_24_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1033_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram1033_left : Option (Grid 12) := box12112_24_gram1033_leftRows.map Grid.ofRows
private theorem box12112_24_gram1033_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1033_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram1033_left := by decide +kernel

private def box12112_24_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1033_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram1033_right : Option (Grid 12) := box12112_24_gram1033_rightRows.map Grid.ofRows
private theorem box12112_24_gram1033_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1033_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram1033_right := by decide +kernel

private theorem box12112_24_gram1034_run : box12112_24_gram1033_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram1033_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram1033_left

private def box12112_24_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1033_left 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram1034_left : Option (Grid 12) := box12112_24_gram1034_leftRows.map Grid.ofRows
private theorem box12112_24_gram1034_left_eq : splitChild? row12112Orientation.signs box12112_24_gram1033_left 0 0 3 6 (78370006716073) false = box12112_24_gram1034_left := by decide +kernel

private def box12112_24_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram1033_left 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram1034_right : Option (Grid 12) := box12112_24_gram1034_rightRows.map Grid.ofRows
private theorem box12112_24_gram1034_right_eq : splitChild? row12112Orientation.signs box12112_24_gram1033_left 0 0 3 6 (78370006716073) true = box12112_24_gram1034_right := by decide +kernel

private def box12112_24_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1034_left.bind (run row12112Orientation.signs 19 0x6321619464324261432164304230619442634031432164304230403143214391916261326032))).map Grid.toRows)
private def box12112_24_gram1035_run0 : Option (Grid 12) := box12112_24_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1035_run0_eq : (box12112_24_gram1034_left.bind (run row12112Orientation.signs 19 0x6321619464324261432164304230619442634031432164304230403143214391916261326032)) = box12112_24_gram1035_run0 := by decide +kernel

private theorem box12112_24_gram1035_run : box12112_24_gram1034_left.bind (run row12112Orientation.signs 19 0x6321619464324261432164304230619442634031432164304230403143214391916261326032) = box12112_24_gram1035_run0 :=
  box12112_24_gram1035_run0_eq

def box12112_24_gram1035 : Tree 12 := .close 19 0x6321619464324261432164304230619442634031432164304230403143214391916261326032
private theorem box12112_24_gram1035_checked : box12112_24_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1034_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1035_run (by decide +kernel)

private def box12112_24_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1034_right.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a46194b172a142b4324031432164304230b387429640314321643042307285403175214321b863b26372634391b387a1947683b8639362))).map Grid.toRows)
private def box12112_24_gram1036_run0 : Option (Grid 12) := box12112_24_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1036_run0_eq : (box12112_24_gram1034_right.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a46194b172a142b4324031432164304230b387429640314321643042307285403175214321b863b26372634391b387a1947683b8639362)) = box12112_24_gram1036_run0 := by decide +kernel

private def box12112_24_gram1036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1036_run0.bind (run row12112Orientation.signs 4 0xb172b142b432b261))).map Grid.toRows)
private def box12112_24_gram1036_run32 : Option (Grid 12) := box12112_24_gram1036_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1036_run32_eq : (box12112_24_gram1036_run0.bind (run row12112Orientation.signs 4 0xb172b142b432b261)) = box12112_24_gram1036_run32 := by decide +kernel

private theorem box12112_24_gram1036_run : box12112_24_gram1034_right.bind (run row12112Orientation.signs 36 0xb172b142b432b2614261432164304230b1a46194b172a142b4324031432164304230b387429640314321643042307285403175214321b863b26372634391b387a1947683b8639362) = box12112_24_gram1036_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb172b142b432b2614261432164304230b1a46194b172a142b4324031432164304230b387429640314321643042307285403175214321b863b26372634391b387a1947683b8639362 box12112_24_gram1036_run0_eq (box12112_24_gram1036_run32_eq)

def box12112_24_gram1036 : Tree 12 := .close 36 0xb172b142b432b2614261432164304230b1a46194b172a142b4324031432164304230b387429640314321643042307285403175214321b863b26372634391b387a1947683b8639362
private theorem box12112_24_gram1036_checked : box12112_24_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1034_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1036_run (by decide +kernel)

def box12112_24_gram1034 : Tree 12 := .split 0 0x0 3 6 (78370006716073) box12112_24_gram1035 box12112_24_gram1036
private theorem box12112_24_gram1034_checked : box12112_24_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1033_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1034_run box12112_24_gram1034_left_eq box12112_24_gram1034_right_eq box12112_24_gram1035_checked box12112_24_gram1036_checked

private def box12112_24_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1033_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a19461949164a95495825482b172a142b432643292614031432142306194b263426340314321643042304031432142857280))).map Grid.toRows)
private def box12112_24_gram1037_run0 : Option (Grid 12) := box12112_24_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1037_run0_eq : (box12112_24_gram1033_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a19461949164a95495825482b172a142b432643292614031432142306194b263426340314321643042304031432142857280)) = box12112_24_gram1037_run0 := by decide +kernel

private theorem box12112_24_gram1037_run : box12112_24_gram1033_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a19461949164a95495825482b172a142b432643292614031432142306194b263426340314321643042304031432142857280) = box12112_24_gram1037_run0 :=
  box12112_24_gram1037_run0_eq

def box12112_24_gram1037 : Tree 12 := .close 32 0xb172b142b432b26142614230b1a4a19461949164a95495825482b172a142b432643292614031432142306194b263426340314321643042304031432142857280
private theorem box12112_24_gram1037_checked : box12112_24_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1033_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1037_run (by decide +kernel)

def box12112_24_gram1033 : Tree 12 := .split 15 0x421040314391936292719162927172637063b16076839163b06361326032 2 8 (-94769787918477) box12112_24_gram1034 box12112_24_gram1037
private theorem box12112_24_gram1033_checked : box12112_24_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1032_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1033_run box12112_24_gram1033_left_eq box12112_24_gram1033_right_eq box12112_24_gram1034_checked box12112_24_gram1037_checked

private def box12112_24_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1032_right.bind (run row12112Orientation.signs 32 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042966432403143214230b263403143214210b387b86343914031936243919271a1947263936291629271b12076837263b0636132))).map Grid.toRows)
private def box12112_24_gram1038_run0 : Option (Grid 12) := box12112_24_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1038_run0_eq : (box12112_24_gram1032_right.bind (run row12112Orientation.signs 32 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042966432403143214230b263403143214210b387b86343914031936243919271a1947263936291629271b12076837263b0636132)) = box12112_24_gram1038_run0 := by decide +kernel

private def box12112_24_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1038_run0.bind (run row12112Orientation.signs 24 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172))).map Grid.toRows)
private def box12112_24_gram1038_run32 : Option (Grid 12) := box12112_24_gram1038_run32Rows.map Grid.ofRows
private theorem box12112_24_gram1038_run32_eq : (box12112_24_gram1038_run0.bind (run row12112Orientation.signs 24 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172)) = box12112_24_gram1038_run32 := by decide +kernel

private theorem box12112_24_gram1038_run : box12112_24_gram1032_right.bind (run row12112Orientation.signs 56 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042966432403143214230b263403143214210b387b86343914031936243919271a1947263936291629271b12076837263b0636132) = box12112_24_gram1038_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042966432403143214230b263403143214210b387b86343914031936243919271a1947263936291629271b12076837263b0636132 box12112_24_gram1038_run0_eq (box12112_24_gram1038_run32_eq)

def box12112_24_gram1038 : Tree 12 := .close 56 0xb271b241b172b142b432b2614230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042966432403143214230b263403143214210b387b86343914031936243919271a1947263936291629271b12076837263b0636132
private theorem box12112_24_gram1038_checked : box12112_24_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1032_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1038_run (by decide +kernel)

def box12112_24_gram1032 : Tree 12 := .split 5 0x42515132516265326582 3 6 (90191445375991) box12112_24_gram1033 box12112_24_gram1038
private theorem box12112_24_gram1032_checked : box12112_24_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1031_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1032_run box12112_24_gram1032_left_eq box12112_24_gram1032_right_eq box12112_24_gram1033_checked box12112_24_gram1038_checked

private def box12112_24_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram1031_right.bind (run row12112Orientation.signs 6 0x108381636182806286328132))).map Grid.toRows)
private def box12112_24_gram1039_run0 : Option (Grid 12) := box12112_24_gram1039_run0Rows.map Grid.ofRows
private theorem box12112_24_gram1039_run0_eq : (box12112_24_gram1031_right.bind (run row12112Orientation.signs 6 0x108381636182806286328132)) = box12112_24_gram1039_run0 := by decide +kernel

private theorem box12112_24_gram1039_run : box12112_24_gram1031_right.bind (run row12112Orientation.signs 6 0x108381636182806286328132) = box12112_24_gram1039_run0 :=
  box12112_24_gram1039_run0_eq

def box12112_24_gram1039 : Tree 12 := .close 6 0x108381636182806286328132
private theorem box12112_24_gram1039_checked : box12112_24_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1031_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram1039_run (by decide +kernel)

def box12112_24_gram1031 : Tree 12 := .split 4 0x8673763261326032 2 8 (-72042579107137) box12112_24_gram1032 box12112_24_gram1039
private theorem box12112_24_gram1031_checked : box12112_24_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram981_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1031_run box12112_24_gram1031_left_eq box12112_24_gram1031_right_eq box12112_24_gram1032_checked box12112_24_gram1039_checked

def box12112_24_gram981 : Tree 12 := .split 15 0x321072832130421032102130321021303210613021303210603272302130 3 6 (66548568056155) box12112_24_gram982 box12112_24_gram1031
theorem box12112_24_gram981_checked : box12112_24_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram879_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram981_run box12112_24_gram981_left_eq box12112_24_gram981_right_eq box12112_24_gram982_checked box12112_24_gram1031_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
