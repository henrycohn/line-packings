module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram145_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_6_gram146_run0 : Option (Grid 12) := box12112_6_gram146_run0Rows.map Grid.ofRows
private theorem box12112_6_gram146_run0_eq : (box12112_6_gram145_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_6_gram146_run0 := by decide +kernel

private theorem box12112_6_gram146_run : box12112_6_gram145_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_6_gram146_run0 :=
  box12112_6_gram146_run0_eq

private def box12112_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram146_run0 0 0 3 6 (-12295930791605) false).map Grid.toRows)
private def box12112_6_gram146_left : Option (Grid 12) := box12112_6_gram146_leftRows.map Grid.ofRows
private theorem box12112_6_gram146_left_eq : splitChild? row12112Orientation.signs box12112_6_gram146_run0 0 0 3 6 (-12295930791605) false = box12112_6_gram146_left := by decide +kernel

private def box12112_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram146_run0 0 0 3 6 (-12295930791605) true).map Grid.toRows)
private def box12112_6_gram146_right : Option (Grid 12) := box12112_6_gram146_rightRows.map Grid.ofRows
private theorem box12112_6_gram146_right_eq : splitChild? row12112Orientation.signs box12112_6_gram146_run0 0 0 3 6 (-12295930791605) true = box12112_6_gram146_right := by decide +kernel

private def box12112_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram146_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_6_gram147_run0 : Option (Grid 12) := box12112_6_gram147_run0Rows.map Grid.ofRows
private theorem box12112_6_gram147_run0_eq : (box12112_6_gram146_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_6_gram147_run0 := by decide +kernel

private theorem box12112_6_gram147_run : box12112_6_gram146_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_6_gram147_run0 :=
  box12112_6_gram147_run0_eq

private def box12112_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram147_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram147_left : Option (Grid 12) := box12112_6_gram147_leftRows.map Grid.ofRows
private theorem box12112_6_gram147_left_eq : splitChild? row12112Orientation.signs box12112_6_gram147_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram147_left := by decide +kernel

private def box12112_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram147_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram147_right : Option (Grid 12) := box12112_6_gram147_rightRows.map Grid.ofRows
private theorem box12112_6_gram147_right_eq : splitChild? row12112Orientation.signs box12112_6_gram147_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram147_right := by decide +kernel

private theorem box12112_6_gram148_run : box12112_6_gram147_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram147_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram147_left

private def box12112_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram147_left 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram148_left : Option (Grid 12) := box12112_6_gram148_leftRows.map Grid.ofRows
private theorem box12112_6_gram148_left_eq : splitChild? row12112Orientation.signs box12112_6_gram147_left 0 0 2 3 (31993138287455) false = box12112_6_gram148_left := by decide +kernel

private def box12112_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram147_left 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram148_right : Option (Grid 12) := box12112_6_gram148_rightRows.map Grid.ofRows
private theorem box12112_6_gram148_right_eq : splitChild? row12112Orientation.signs box12112_6_gram147_left 0 0 2 3 (31993138287455) true = box12112_6_gram148_right := by decide +kernel

private def box12112_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram148_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b276768372837263863251324210768351635162865265322130))).map Grid.toRows)
private def box12112_6_gram149_run0 : Option (Grid 12) := box12112_6_gram149_run0Rows.map Grid.ofRows
private theorem box12112_6_gram149_run0_eq : (box12112_6_gram148_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b276768372837263863251324210768351635162865265322130)) = box12112_6_gram149_run0 := by decide +kernel

private theorem box12112_6_gram149_run : box12112_6_gram148_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b276768372837263863251324210768351635162865265322130) = box12112_6_gram149_run0 :=
  box12112_6_gram149_run0_eq

private def box12112_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram149_run0 0 0 3 6 (-24372421880738) false).map Grid.toRows)
private def box12112_6_gram149_left : Option (Grid 12) := box12112_6_gram149_leftRows.map Grid.ofRows
private theorem box12112_6_gram149_left_eq : splitChild? row12112Orientation.signs box12112_6_gram149_run0 0 0 3 6 (-24372421880738) false = box12112_6_gram149_left := by decide +kernel

private def box12112_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram149_run0 0 0 3 6 (-24372421880738) true).map Grid.toRows)
private def box12112_6_gram149_right : Option (Grid 12) := box12112_6_gram149_rightRows.map Grid.ofRows
private theorem box12112_6_gram149_right_eq : splitChild? row12112Orientation.signs box12112_6_gram149_run0 0 0 3 6 (-24372421880738) true = box12112_6_gram149_right := by decide +kernel

private def box12112_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram149_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253b372a3414310a385726343b2a152b43242314031a2b8a8b576b3b873b26343b2b372b832b532425154bab2637263b372b532b432425154ba76b3b263b372b532b2637263b37276b3b2635163b37265326132))).map Grid.toRows)
private def box12112_6_gram150_run0 : Option (Grid 12) := box12112_6_gram150_run0Rows.map Grid.ofRows
private theorem box12112_6_gram150_run0_eq : (box12112_6_gram149_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253b372a3414310a385726343b2a152b43242314031a2b8a8b576b3b873b26343b2b372b832b532425154bab2637263b372b532b432425154ba76b3b263b372b532b2637263b37276b3b2635163b37265326132)) = box12112_6_gram150_run0 := by decide +kernel

private def box12112_6_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram150_run0.bind (run row12112Orientation.signs 12 0xb2a3b263a253b372a3414310a385726343b2a152b4324231))).map Grid.toRows)
private def box12112_6_gram150_run32 : Option (Grid 12) := box12112_6_gram150_run32Rows.map Grid.ofRows
private theorem box12112_6_gram150_run32_eq : (box12112_6_gram150_run0.bind (run row12112Orientation.signs 12 0xb2a3b263a253b372a3414310a385726343b2a152b4324231)) = box12112_6_gram150_run32 := by decide +kernel

private theorem box12112_6_gram150_run : box12112_6_gram149_left.bind (run row12112Orientation.signs 44 0xb2a3b263a253b372a3414310a385726343b2a152b43242314031a2b8a8b576b3b873b26343b2b372b832b532425154bab2637263b372b532b432425154ba76b3b263b372b532b2637263b37276b3b2635163b37265326132) = box12112_6_gram150_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb2a3b263a253b372a3414310a385726343b2a152b43242314031a2b8a8b576b3b873b26343b2b372b832b532425154bab2637263b372b532b432425154ba76b3b263b372b532b2637263b37276b3b2635163b37265326132 box12112_6_gram150_run0_eq (box12112_6_gram150_run32_eq)

def box12112_6_gram150 : Tree 12 := .close 44 0xb2a3b263a253b372a3414310a385726343b2a152b43242314031a2b8a8b576b3b873b26343b2b372b832b532425154bab2637263b372b532b432425154ba76b3b263b372b532b2637263b37276b3b2635163b37265326132
private theorem box12112_6_gram150_checked : box12112_6_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram150_run (by decide +kernel)

private def box12112_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram149_right.bind (run row12112Orientation.signs 27 0xb2a3a253a3414310a3b543b2a152b5324251403154baa2b8a8b543b2b372b832b432425154baa3b6b873b563b2635163b37265326132))).map Grid.toRows)
private def box12112_6_gram151_run0 : Option (Grid 12) := box12112_6_gram151_run0Rows.map Grid.ofRows
private theorem box12112_6_gram151_run0_eq : (box12112_6_gram149_right.bind (run row12112Orientation.signs 27 0xb2a3a253a3414310a3b543b2a152b5324251403154baa2b8a8b543b2b372b832b432425154baa3b6b873b563b2635163b37265326132)) = box12112_6_gram151_run0 := by decide +kernel

private theorem box12112_6_gram151_run : box12112_6_gram149_right.bind (run row12112Orientation.signs 27 0xb2a3a253a3414310a3b543b2a152b5324251403154baa2b8a8b543b2b372b832b432425154baa3b6b873b563b2635163b37265326132) = box12112_6_gram151_run0 :=
  box12112_6_gram151_run0_eq

def box12112_6_gram151 : Tree 12 := .close 27 0xb2a3a253a3414310a3b543b2a152b5324251403154baa2b8a8b543b2b372b832b432425154baa3b6b873b563b2635163b37265326132
private theorem box12112_6_gram151_checked : box12112_6_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram149_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram151_run (by decide +kernel)

def box12112_6_gram149 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b276768372837263863251324210768351635162865265322130 3 6 (-24372421880738) box12112_6_gram150 box12112_6_gram151
private theorem box12112_6_gram149_checked : box12112_6_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram148_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram149_run box12112_6_gram149_left_eq box12112_6_gram149_right_eq box12112_6_gram150_checked box12112_6_gram151_checked

private def box12112_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram148_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285503275217283726351635063516286526532513260322130))).map Grid.toRows)
private def box12112_6_gram152_run0 : Option (Grid 12) := box12112_6_gram152_run0Rows.map Grid.ofRows
private theorem box12112_6_gram152_run0_eq : (box12112_6_gram148_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285503275217283726351635063516286526532513260322130)) = box12112_6_gram152_run0 := by decide +kernel

private theorem box12112_6_gram152_run : box12112_6_gram148_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285503275217283726351635063516286526532513260322130) = box12112_6_gram152_run0 :=
  box12112_6_gram152_run0_eq

private def box12112_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram152_run0 0 0 3 6 (-24372421880738) false).map Grid.toRows)
private def box12112_6_gram152_left : Option (Grid 12) := box12112_6_gram152_leftRows.map Grid.ofRows
private theorem box12112_6_gram152_left_eq : splitChild? row12112Orientation.signs box12112_6_gram152_run0 0 0 3 6 (-24372421880738) false = box12112_6_gram152_left := by decide +kernel

private def box12112_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram152_run0 0 0 3 6 (-24372421880738) true).map Grid.toRows)
private def box12112_6_gram152_right : Option (Grid 12) := box12112_6_gram152_rightRows.map Grid.ofRows
private theorem box12112_6_gram152_right_eq : splitChild? row12112Orientation.signs box12112_6_gram152_run0 0 0 3 6 (-24372421880738) true = box12112_6_gram152_right := by decide +kernel

private def box12112_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram152_left.bind (run row12112Orientation.signs 5 0xb1659362713261329271))).map Grid.toRows)
private def box12112_6_gram153_run0 : Option (Grid 12) := box12112_6_gram153_run0Rows.map Grid.ofRows
private theorem box12112_6_gram153_run0_eq : (box12112_6_gram152_left.bind (run row12112Orientation.signs 5 0xb1659362713261329271)) = box12112_6_gram153_run0 := by decide +kernel

private theorem box12112_6_gram153_run : box12112_6_gram152_left.bind (run row12112Orientation.signs 5 0xb1659362713261329271) = box12112_6_gram153_run0 :=
  box12112_6_gram153_run0_eq

private def box12112_6_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram153_run0 0 0 2 8 (-146251957670236) false).map Grid.toRows)
private def box12112_6_gram153_left : Option (Grid 12) := box12112_6_gram153_leftRows.map Grid.ofRows
private theorem box12112_6_gram153_left_eq : splitChild? row12112Orientation.signs box12112_6_gram153_run0 0 0 2 8 (-146251957670236) false = box12112_6_gram153_left := by decide +kernel

private def box12112_6_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram153_run0 0 0 2 8 (-146251957670236) true).map Grid.toRows)
private def box12112_6_gram153_right : Option (Grid 12) := box12112_6_gram153_rightRows.map Grid.ofRows
private theorem box12112_6_gram153_right_eq : splitChild? row12112Orientation.signs box12112_6_gram153_run0 0 0 2 8 (-146251957670236) true = box12112_6_gram153_right := by decide +kernel

private def box12112_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram153_left.bind (run row12112Orientation.signs 26 0x61988196619464838692863281328491439192718296819692867285819391838692936275327132927192867283918386328132))).map Grid.toRows)
private def box12112_6_gram154_run0 : Option (Grid 12) := box12112_6_gram154_run0Rows.map Grid.ofRows
private theorem box12112_6_gram154_run0_eq : (box12112_6_gram153_left.bind (run row12112Orientation.signs 26 0x61988196619464838692863281328491439192718296819692867285819391838692936275327132927192867283918386328132)) = box12112_6_gram154_run0 := by decide +kernel

private theorem box12112_6_gram154_run : box12112_6_gram153_left.bind (run row12112Orientation.signs 26 0x61988196619464838692863281328491439192718296819692867285819391838692936275327132927192867283918386328132) = box12112_6_gram154_run0 :=
  box12112_6_gram154_run0_eq

def box12112_6_gram154 : Tree 12 := .close 26 0x61988196619464838692863281328491439192718296819692867285819391838692936275327132927192867283918386328132
private theorem box12112_6_gram154_checked : box12112_6_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram154_run (by decide +kernel)

private def box12112_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram153_right.bind (run row12112Orientation.signs 22 0x9762763272b192712130321021b7b1a5a194b563b263b37291726532713251329286b2767683728353828632))).map Grid.toRows)
private def box12112_6_gram155_run0 : Option (Grid 12) := box12112_6_gram155_run0Rows.map Grid.ofRows
private theorem box12112_6_gram155_run0_eq : (box12112_6_gram153_right.bind (run row12112Orientation.signs 22 0x9762763272b192712130321021b7b1a5a194b563b263b37291726532713251329286b2767683728353828632)) = box12112_6_gram155_run0 := by decide +kernel

private theorem box12112_6_gram155_run : box12112_6_gram153_right.bind (run row12112Orientation.signs 22 0x9762763272b192712130321021b7b1a5a194b563b263b37291726532713251329286b2767683728353828632) = box12112_6_gram155_run0 :=
  box12112_6_gram155_run0_eq

def box12112_6_gram155 : Tree 12 := .close 22 0x9762763272b192712130321021b7b1a5a194b563b263b37291726532713251329286b2767683728353828632
private theorem box12112_6_gram155_checked : box12112_6_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram155_run (by decide +kernel)

def box12112_6_gram153 : Tree 12 := .split 5 0xb1659362713261329271 2 8 (-146251957670236) box12112_6_gram154 box12112_6_gram155
private theorem box12112_6_gram153_checked : box12112_6_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram153_run box12112_6_gram153_left_eq box12112_6_gram153_right_eq box12112_6_gram154_checked box12112_6_gram155_checked

private def box12112_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram152_right.bind (run row12112Orientation.signs 8 0xb1659362865275326532613260329271))).map Grid.toRows)
private def box12112_6_gram156_run0 : Option (Grid 12) := box12112_6_gram156_run0Rows.map Grid.ofRows
private theorem box12112_6_gram156_run0_eq : (box12112_6_gram152_right.bind (run row12112Orientation.signs 8 0xb1659362865275326532613260329271)) = box12112_6_gram156_run0 := by decide +kernel

private theorem box12112_6_gram156_run : box12112_6_gram152_right.bind (run row12112Orientation.signs 8 0xb1659362865275326532613260329271) = box12112_6_gram156_run0 :=
  box12112_6_gram156_run0_eq

private def box12112_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram156_run0 0 0 2 8 (-146251957670236) false).map Grid.toRows)
private def box12112_6_gram156_left : Option (Grid 12) := box12112_6_gram156_leftRows.map Grid.ofRows
private theorem box12112_6_gram156_left_eq : splitChild? row12112Orientation.signs box12112_6_gram156_run0 0 0 2 8 (-146251957670236) false = box12112_6_gram156_left := by decide +kernel

private def box12112_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram156_run0 0 0 2 8 (-146251957670236) true).map Grid.toRows)
private def box12112_6_gram156_right : Option (Grid 12) := box12112_6_gram156_rightRows.map Grid.ofRows
private theorem box12112_6_gram156_right_eq : splitChild? row12112Orientation.signs box12112_6_gram156_run0 0 0 2 8 (-146251957670236) true = box12112_6_gram156_right := by decide +kernel

private def box12112_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram156_left.bind (run row12112Orientation.signs 32 0x619861b78196b176b1a57683b56365825182b1728690619881969086b376b2767683816390718690906595827132703292719071728590659183936275327132703292867285a194728391835082805286328132))).map Grid.toRows)
private def box12112_6_gram157_run0 : Option (Grid 12) := box12112_6_gram157_run0Rows.map Grid.ofRows
private theorem box12112_6_gram157_run0_eq : (box12112_6_gram156_left.bind (run row12112Orientation.signs 32 0x619861b78196b176b1a57683b56365825182b1728690619881969086b376b2767683816390718690906595827132703292719071728590659183936275327132703292867285a194728391835082805286328132)) = box12112_6_gram157_run0 := by decide +kernel

private def box12112_6_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram157_run0.bind (run row12112Orientation.signs 10 0x619861b78196b176b1a57683b56365825182b172))).map Grid.toRows)
private def box12112_6_gram157_run32 : Option (Grid 12) := box12112_6_gram157_run32Rows.map Grid.ofRows
private theorem box12112_6_gram157_run32_eq : (box12112_6_gram157_run0.bind (run row12112Orientation.signs 10 0x619861b78196b176b1a57683b56365825182b172)) = box12112_6_gram157_run32 := by decide +kernel

private theorem box12112_6_gram157_run : box12112_6_gram156_left.bind (run row12112Orientation.signs 42 0x619861b78196b176b1a57683b56365825182b1728690619881969086b376b2767683816390718690906595827132703292719071728590659183936275327132703292867285a194728391835082805286328132) = box12112_6_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x619861b78196b176b1a57683b56365825182b1728690619881969086b376b2767683816390718690906595827132703292719071728590659183936275327132703292867285a194728391835082805286328132 box12112_6_gram157_run0_eq (box12112_6_gram157_run32_eq)

def box12112_6_gram157 : Tree 12 := .close 42 0x619861b78196b176b1a57683b56365825182b1728690619881969086b376b2767683816390718690906595827132703292719071728590659183936275327132703292867285a194728391835082805286328132
private theorem box12112_6_gram157_checked : box12112_6_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram157_run (by decide +kernel)

private def box12112_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram156_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b263b3729362713251329286b2767683728386328132))).map Grid.toRows)
private def box12112_6_gram158_run0 : Option (Grid 12) := box12112_6_gram158_run0Rows.map Grid.ofRows
private theorem box12112_6_gram158_run0_eq : (box12112_6_gram156_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b263b3729362713251329286b2767683728386328132)) = box12112_6_gram158_run0 := by decide +kernel

private theorem box12112_6_gram158_run : box12112_6_gram156_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b263b3729362713251329286b2767683728386328132) = box12112_6_gram158_run0 :=
  box12112_6_gram158_run0_eq

def box12112_6_gram158 : Tree 12 := .close 16 0x21b7b1a5a1949183b563b263b3729362713251329286b2767683728386328132
private theorem box12112_6_gram158_checked : box12112_6_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram158_run (by decide +kernel)

def box12112_6_gram156 : Tree 12 := .split 8 0xb1659362865275326532613260329271 2 8 (-146251957670236) box12112_6_gram157 box12112_6_gram158
private theorem box12112_6_gram156_checked : box12112_6_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram156_run box12112_6_gram156_left_eq box12112_6_gram156_right_eq box12112_6_gram157_checked box12112_6_gram158_checked

def box12112_6_gram152 : Tree 12 := .split 19 0x7285753272857532728575327285503275217283726351635063516286526532513260322130 3 6 (-24372421880738) box12112_6_gram153 box12112_6_gram156
private theorem box12112_6_gram152_checked : box12112_6_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram148_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram152_run box12112_6_gram152_left_eq box12112_6_gram152_right_eq box12112_6_gram153_checked box12112_6_gram156_checked

def box12112_6_gram148 : Tree 12 := .split 0 0x0 2 3 (31993138287455) box12112_6_gram149 box12112_6_gram152
private theorem box12112_6_gram148_checked : box12112_6_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram148_run box12112_6_gram148_left_eq box12112_6_gram148_right_eq box12112_6_gram149_checked box12112_6_gram152_checked

private def box12112_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram147_right.bind (run row12112Orientation.signs 32 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132b3875386b873b563b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_6_gram159_run0 : Option (Grid 12) := box12112_6_gram159_run0Rows.map Grid.ofRows
private theorem box12112_6_gram159_run0_eq : (box12112_6_gram147_right.bind (run row12112Orientation.signs 32 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132b3875386b873b563b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652)) = box12112_6_gram159_run0 := by decide +kernel

private def box12112_6_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram159_run0.bind (run row12112Orientation.signs 20 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132))).map Grid.toRows)
private def box12112_6_gram159_run32 : Option (Grid 12) := box12112_6_gram159_run32Rows.map Grid.ofRows
private theorem box12112_6_gram159_run32_eq : (box12112_6_gram159_run0.bind (run row12112Orientation.signs 20 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132)) = box12112_6_gram159_run32 := by decide +kernel

private theorem box12112_6_gram159_run : box12112_6_gram147_right.bind (run row12112Orientation.signs 52 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132b3875386b873b563b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652) = box12112_6_gram159_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132b3875386b873b563b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652 box12112_6_gram159_run0_eq (box12112_6_gram159_run32_eq)

private def box12112_6_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram159_run32 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram159_left : Option (Grid 12) := box12112_6_gram159_leftRows.map Grid.ofRows
private theorem box12112_6_gram159_left_eq : splitChild? row12112Orientation.signs box12112_6_gram159_run32 0 0 2 3 (31993138287455) false = box12112_6_gram159_left := by decide +kernel

private def box12112_6_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram159_run32 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram159_right : Option (Grid 12) := box12112_6_gram159_rightRows.map Grid.ofRows
private theorem box12112_6_gram159_right_eq : splitChild? row12112Orientation.signs box12112_6_gram159_run32 0 0 2 3 (31993138287455) true = box12112_6_gram159_right := by decide +kernel

private def box12112_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram159_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b8328632b532653281322130))).map Grid.toRows)
private def box12112_6_gram160_run0 : Option (Grid 12) := box12112_6_gram160_run0Rows.map Grid.ofRows
private theorem box12112_6_gram160_run0_eq : (box12112_6_gram159_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b8328632b532653281322130)) = box12112_6_gram160_run0 := by decide +kernel

private theorem box12112_6_gram160_run : box12112_6_gram159_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b8328632b532653281322130) = box12112_6_gram160_run0 :=
  box12112_6_gram160_run0_eq

def box12112_6_gram160 : Tree 12 := .close 18 0x51baa1b8a187a8b5b873b563b1325132a7b8b3875386a8b5b8328632b532653281322130
private theorem box12112_6_gram160_checked : box12112_6_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram160_run (by decide +kernel)

private def box12112_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram159_right.bind (run row12112Orientation.signs 19 0x51bab1a5a152b532b1325132a2b8b3875386a8b5a28586b3b873b563b263b832b53265322130))).map Grid.toRows)
private def box12112_6_gram161_run0 : Option (Grid 12) := box12112_6_gram161_run0Rows.map Grid.ofRows
private theorem box12112_6_gram161_run0_eq : (box12112_6_gram159_right.bind (run row12112Orientation.signs 19 0x51bab1a5a152b532b1325132a2b8b3875386a8b5a28586b3b873b563b263b832b53265322130)) = box12112_6_gram161_run0 := by decide +kernel

private theorem box12112_6_gram161_run : box12112_6_gram159_right.bind (run row12112Orientation.signs 19 0x51bab1a5a152b532b1325132a2b8b3875386a8b5a28586b3b873b563b263b832b53265322130) = box12112_6_gram161_run0 :=
  box12112_6_gram161_run0_eq

def box12112_6_gram161 : Tree 12 := .close 19 0x51bab1a5a152b532b1325132a2b8b3875386a8b5a28586b3b873b563b263b832b53265322130
private theorem box12112_6_gram161_checked : box12112_6_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram161_run (by decide +kernel)

def box12112_6_gram159 : Tree 12 := .split 52 0xb387538686b3b873b263b832b387b873b26381638153b8325132b387b873b263516351b2b832b132b3875386b873b563b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b173b263b372b276768372837263863276838652 2 3 (31993138287455) box12112_6_gram160 box12112_6_gram161
private theorem box12112_6_gram159_checked : box12112_6_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram147_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram159_run box12112_6_gram159_left_eq box12112_6_gram159_right_eq box12112_6_gram160_checked box12112_6_gram161_checked

def box12112_6_gram147 : Tree 12 := .split 2 0x65326132 2 8 (-134486167441727) box12112_6_gram148 box12112_6_gram159
private theorem box12112_6_gram147_checked : box12112_6_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram147_run box12112_6_gram147_left_eq box12112_6_gram147_right_eq box12112_6_gram148_checked box12112_6_gram159_checked

private def box12112_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram146_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_6_gram162_run0 : Option (Grid 12) := box12112_6_gram162_run0Rows.map Grid.ofRows
private theorem box12112_6_gram162_run0_eq : (box12112_6_gram146_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_6_gram162_run0 := by decide +kernel

private theorem box12112_6_gram162_run : box12112_6_gram146_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_6_gram162_run0 :=
  box12112_6_gram162_run0_eq

private def box12112_6_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram162_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram162_left : Option (Grid 12) := box12112_6_gram162_leftRows.map Grid.ofRows
private theorem box12112_6_gram162_left_eq : splitChild? row12112Orientation.signs box12112_6_gram162_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram162_left := by decide +kernel

private def box12112_6_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram162_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram162_right : Option (Grid 12) := box12112_6_gram162_rightRows.map Grid.ofRows
private theorem box12112_6_gram162_right_eq : splitChild? row12112Orientation.signs box12112_6_gram162_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram162_right := by decide +kernel

private theorem box12112_6_gram163_run : box12112_6_gram162_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram162_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram162_left

private def box12112_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram162_left 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram163_left : Option (Grid 12) := box12112_6_gram163_leftRows.map Grid.ofRows
private theorem box12112_6_gram163_left_eq : splitChild? row12112Orientation.signs box12112_6_gram162_left 0 0 2 3 (31993138287455) false = box12112_6_gram163_left := by decide +kernel

private def box12112_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram162_left 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram163_right : Option (Grid 12) := box12112_6_gram163_rightRows.map Grid.ofRows
private theorem box12112_6_gram163_right_eq : splitChild? row12112Orientation.signs box12112_6_gram162_left 0 0 2 3 (31993138287455) true = box12112_6_gram163_right := by decide +kernel

private def box12112_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram163_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a3b5b56343b24251403154ba43b2b372a152b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283726342107683b263516386526532613251322130))).map Grid.toRows)
private def box12112_6_gram164_run0 : Option (Grid 12) := box12112_6_gram164_run0Rows.map Grid.ofRows
private theorem box12112_6_gram164_run0_eq : (box12112_6_gram163_left.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a3b5b56343b24251403154ba43b2b372a152b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283726342107683b263516386526532613251322130)) = box12112_6_gram164_run0 := by decide +kernel

private def box12112_6_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram164_run0.bind (run row12112Orientation.signs 5 0xb2a3a253a3414310a3b5))).map Grid.toRows)
private def box12112_6_gram164_run32 : Option (Grid 12) := box12112_6_gram164_run32Rows.map Grid.ofRows
private theorem box12112_6_gram164_run32_eq : (box12112_6_gram164_run0.bind (run row12112Orientation.signs 5 0xb2a3a253a3414310a3b5)) = box12112_6_gram164_run32 := by decide +kernel

private theorem box12112_6_gram164_run : box12112_6_gram163_left.bind (run row12112Orientation.signs 37 0xb2a3a253a3414310a3b5b56343b24251403154ba43b2b372a152b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283726342107683b263516386526532613251322130) = box12112_6_gram164_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb2a3a253a3414310a3b5b56343b24251403154ba43b2b372a152b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283726342107683b263516386526532613251322130 box12112_6_gram164_run0_eq (box12112_6_gram164_run32_eq)

def box12112_6_gram164 : Tree 12 := .close 37 0xb2a3a253a3414310a3b5b56343b24251403154ba43b2b372a152b432425154baa2b8a3b6a8b5b873b563b263b372b832b263b3727283726342107683b263516386526532613251322130
private theorem box12112_6_gram164_checked : box12112_6_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram164_run (by decide +kernel)

private def box12112_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram163_right.bind (run row12112Orientation.signs 15 0x728575327285753272857521726376837283b16286528132613251322130))).map Grid.toRows)
private def box12112_6_gram165_run0 : Option (Grid 12) := box12112_6_gram165_run0Rows.map Grid.ofRows
private theorem box12112_6_gram165_run0_eq : (box12112_6_gram163_right.bind (run row12112Orientation.signs 15 0x728575327285753272857521726376837283b16286528132613251322130)) = box12112_6_gram165_run0 := by decide +kernel

private theorem box12112_6_gram165_run : box12112_6_gram163_right.bind (run row12112Orientation.signs 15 0x728575327285753272857521726376837283b16286528132613251322130) = box12112_6_gram165_run0 :=
  box12112_6_gram165_run0_eq

private def box12112_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram165_run0 0 0 3 6 (-219439702473) false).map Grid.toRows)
private def box12112_6_gram165_left : Option (Grid 12) := box12112_6_gram165_leftRows.map Grid.ofRows
private theorem box12112_6_gram165_left_eq : splitChild? row12112Orientation.signs box12112_6_gram165_run0 0 0 3 6 (-219439702473) false = box12112_6_gram165_left := by decide +kernel

private def box12112_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram165_run0 0 0 3 6 (-219439702473) true).map Grid.toRows)
private def box12112_6_gram165_right : Option (Grid 12) := box12112_6_gram165_rightRows.map Grid.ofRows
private theorem box12112_6_gram165_right_eq : splitChild? row12112Orientation.signs box12112_6_gram165_run0 0 0 3 6 (-219439702473) true = box12112_6_gram165_right := by decide +kernel

private def box12112_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram165_left.bind (run row12112Orientation.signs 5 0xb2639362753265329271))).map Grid.toRows)
private def box12112_6_gram166_run0 : Option (Grid 12) := box12112_6_gram166_run0Rows.map Grid.ofRows
private theorem box12112_6_gram166_run0_eq : (box12112_6_gram165_left.bind (run row12112Orientation.signs 5 0xb2639362753265329271)) = box12112_6_gram166_run0 := by decide +kernel

private theorem box12112_6_gram166_run : box12112_6_gram165_left.bind (run row12112Orientation.signs 5 0xb2639362753265329271) = box12112_6_gram166_run0 :=
  box12112_6_gram166_run0_eq

private def box12112_6_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram166_run0 0 0 2 8 (-146251957670236) false).map Grid.toRows)
private def box12112_6_gram166_left : Option (Grid 12) := box12112_6_gram166_leftRows.map Grid.ofRows
private theorem box12112_6_gram166_left_eq : splitChild? row12112Orientation.signs box12112_6_gram166_run0 0 0 2 8 (-146251957670236) false = box12112_6_gram166_left := by decide +kernel

private def box12112_6_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram166_run0 0 0 2 8 (-146251957670236) true).map Grid.toRows)
private def box12112_6_gram166_right : Option (Grid 12) := box12112_6_gram166_rightRows.map Grid.ofRows
private theorem box12112_6_gram166_right_eq : splitChild? row12112Orientation.signs box12112_6_gram166_run0 0 0 2 8 (-146251957670236) true = box12112_6_gram166_right := by decide +kernel

private def box12112_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram166_left.bind (run row12112Orientation.signs 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b1727285b263b372753271327285b263b37275327285a194728391838132))).map Grid.toRows)
private def box12112_6_gram167_run0 : Option (Grid 12) := box12112_6_gram167_run0Rows.map Grid.ofRows
private theorem box12112_6_gram167_run0_eq : (box12112_6_gram166_left.bind (run row12112Orientation.signs 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b1727285b263b372753271327285b263b37275327285a194728391838132)) = box12112_6_gram167_run0 := by decide +kernel

private theorem box12112_6_gram167_run : box12112_6_gram166_left.bind (run row12112Orientation.signs 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b1727285b263b372753271327285b263b37275327285a194728391838132) = box12112_6_gram167_run0 :=
  box12112_6_gram167_run0_eq

def box12112_6_gram167 : Tree 12 := .close 24 0xa152a2b1a25151ba21b7b1a5b563b263b372b1727285b263b372753271327285b263b37275327285a194728391838132
private theorem box12112_6_gram167_checked : box12112_6_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram166_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram167_run (by decide +kernel)

private def box12112_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram166_right.bind (run row12112Orientation.signs 17 0x312021b7b1a5b563b263b3726532713251325386b276a19476837283918386328132))).map Grid.toRows)
private def box12112_6_gram168_run0 : Option (Grid 12) := box12112_6_gram168_run0Rows.map Grid.ofRows
private theorem box12112_6_gram168_run0_eq : (box12112_6_gram166_right.bind (run row12112Orientation.signs 17 0x312021b7b1a5b563b263b3726532713251325386b276a19476837283918386328132)) = box12112_6_gram168_run0 := by decide +kernel

private theorem box12112_6_gram168_run : box12112_6_gram166_right.bind (run row12112Orientation.signs 17 0x312021b7b1a5b563b263b3726532713251325386b276a19476837283918386328132) = box12112_6_gram168_run0 :=
  box12112_6_gram168_run0_eq

def box12112_6_gram168 : Tree 12 := .close 17 0x312021b7b1a5b563b263b3726532713251325386b276a19476837283918386328132
private theorem box12112_6_gram168_checked : box12112_6_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram166_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram168_run (by decide +kernel)

def box12112_6_gram166 : Tree 12 := .split 5 0xb2639362753265329271 2 8 (-146251957670236) box12112_6_gram167 box12112_6_gram168
private theorem box12112_6_gram166_checked : box12112_6_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram166_run box12112_6_gram166_left_eq box12112_6_gram166_right_eq box12112_6_gram167_checked box12112_6_gram168_checked

private def box12112_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram165_right.bind (run row12112Orientation.signs 21 0x51bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372a1949183b263936265329271))).map Grid.toRows)
private def box12112_6_gram169_run0 : Option (Grid 12) := box12112_6_gram169_run0Rows.map Grid.ofRows
private theorem box12112_6_gram169_run0_eq : (box12112_6_gram165_right.bind (run row12112Orientation.signs 21 0x51bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372a1949183b263936265329271)) = box12112_6_gram169_run0 := by decide +kernel

private theorem box12112_6_gram169_run : box12112_6_gram165_right.bind (run row12112Orientation.signs 21 0x51bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372a1949183b263936265329271) = box12112_6_gram169_run0 :=
  box12112_6_gram169_run0_eq

def box12112_6_gram169 : Tree 12 := .close 21 0x51bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372a1949183b263936265329271
private theorem box12112_6_gram169_checked : box12112_6_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram169_run (by decide +kernel)

def box12112_6_gram165 : Tree 12 := .split 15 0x728575327285753272857521726376837283b16286528132613251322130 3 6 (-219439702473) box12112_6_gram166 box12112_6_gram169
private theorem box12112_6_gram165_checked : box12112_6_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram165_run box12112_6_gram165_left_eq box12112_6_gram165_right_eq box12112_6_gram166_checked box12112_6_gram169_checked

def box12112_6_gram163 : Tree 12 := .split 0 0x0 2 3 (31993138287455) box12112_6_gram164 box12112_6_gram165
private theorem box12112_6_gram163_checked : box12112_6_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram163_run box12112_6_gram163_left_eq box12112_6_gram163_right_eq box12112_6_gram164_checked box12112_6_gram165_checked

private def box12112_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram162_right.bind (run row12112Orientation.signs 32 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832a2b8b387b873b263b832b387b873b263b832b387a8b5b873b863b563b263b37242989283b173b263b3729362653253869286b276768372837263863276838652))).map Grid.toRows)
private def box12112_6_gram170_run0 : Option (Grid 12) := box12112_6_gram170_run0Rows.map Grid.ofRows
private theorem box12112_6_gram170_run0_eq : (box12112_6_gram162_right.bind (run row12112Orientation.signs 32 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832a2b8b387b873b263b832b387b873b263b832b387a8b5b873b863b563b263b37242989283b173b263b3729362653253869286b276768372837263863276838652)) = box12112_6_gram170_run0 := by decide +kernel

private def box12112_6_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram170_run0.bind (run row12112Orientation.signs 28 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832))).map Grid.toRows)
private def box12112_6_gram170_run32 : Option (Grid 12) := box12112_6_gram170_run32Rows.map Grid.ofRows
private theorem box12112_6_gram170_run32_eq : (box12112_6_gram170_run0.bind (run row12112Orientation.signs 28 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832)) = box12112_6_gram170_run32 := by decide +kernel

private theorem box12112_6_gram170_run : box12112_6_gram162_right.bind (run row12112Orientation.signs 60 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832a2b8b387b873b263b832b387b873b263b832b387a8b5b873b863b563b263b37242989283b173b263b3729362653253869286b276768372837263863276838652) = box12112_6_gram170_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832a2b8b387b873b263b832b387b873b263b832b387a8b5b873b863b563b263b37242989283b173b263b3729362653253869286b276768372837263863276838652 box12112_6_gram170_run0_eq (box12112_6_gram170_run32_eq)

def box12112_6_gram170 : Tree 12 := .close 60 0xb231213032b8b387b1a4b873b263a152b832b432425154baa2b8b38742a5b873b563b832b4325132a2b8b3875386a8b542a5b873b263b832a2b8b387b873b263b832b387b873b263b832b387a8b5b873b863b563b263b37242989283b173b263b3729362653253869286b276768372837263863276838652
private theorem box12112_6_gram170_checked : box12112_6_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram170_run (by decide +kernel)

def box12112_6_gram162 : Tree 12 := .split 4 0x5163516265326132 2 8 (-134486167441727) box12112_6_gram163 box12112_6_gram170
private theorem box12112_6_gram162_checked : box12112_6_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram162_run box12112_6_gram162_left_eq box12112_6_gram162_right_eq box12112_6_gram163_checked box12112_6_gram170_checked

def box12112_6_gram146 : Tree 12 := .split 1 0x2130 3 6 (-12295930791605) box12112_6_gram147 box12112_6_gram162
theorem box12112_6_gram146_checked : box12112_6_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram146_run box12112_6_gram146_left_eq box12112_6_gram146_right_eq box12112_6_gram147_checked box12112_6_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
