module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram799_right.bind (run row12112Orientation.signs 15 0x321072832130421032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_22_gram891_run0 : Option (Grid 12) := box12112_22_gram891_run0Rows.map Grid.ofRows
private theorem box12112_22_gram891_run0_eq : (box12112_22_gram799_right.bind (run row12112Orientation.signs 15 0x321072832130421032102130321021303210613021303210603272302130)) = box12112_22_gram891_run0 := by decide +kernel

private theorem box12112_22_gram891_run : box12112_22_gram799_right.bind (run row12112Orientation.signs 15 0x321072832130421032102130321021303210613021303210603272302130) = box12112_22_gram891_run0 :=
  box12112_22_gram891_run0_eq

private def box12112_22_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram891_run0 0 0 3 6 (65826233626562) false).map Grid.toRows)
private def box12112_22_gram891_left : Option (Grid 12) := box12112_22_gram891_leftRows.map Grid.ofRows
private theorem box12112_22_gram891_left_eq : splitChild? row12112Orientation.signs box12112_22_gram891_run0 0 0 3 6 (65826233626562) false = box12112_22_gram891_left := by decide +kernel

private def box12112_22_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram891_run0 0 0 3 6 (65826233626562) true).map Grid.toRows)
private def box12112_22_gram891_right : Option (Grid 12) := box12112_22_gram891_rightRows.map Grid.ofRows
private theorem box12112_22_gram891_right_eq : splitChild? row12112Orientation.signs box12112_22_gram891_run0 0 0 3 6 (65826233626562) true = box12112_22_gram891_right := by decide +kernel

private def box12112_22_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram891_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032))).map Grid.toRows)
private def box12112_22_gram892_run0 : Option (Grid 12) := box12112_22_gram892_run0Rows.map Grid.ofRows
private theorem box12112_22_gram892_run0_eq : (box12112_22_gram891_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032)) = box12112_22_gram892_run0 := by decide +kernel

private theorem box12112_22_gram892_run : box12112_22_gram891_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032) = box12112_22_gram892_run0 :=
  box12112_22_gram892_run0_eq

private def box12112_22_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram892_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram892_left : Option (Grid 12) := box12112_22_gram892_leftRows.map Grid.ofRows
private theorem box12112_22_gram892_left_eq : splitChild? row12112Orientation.signs box12112_22_gram892_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram892_left := by decide +kernel

private def box12112_22_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram892_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram892_right : Option (Grid 12) := box12112_22_gram892_rightRows.map Grid.ofRows
private theorem box12112_22_gram892_right_eq : splitChild? row12112Orientation.signs box12112_22_gram892_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram892_right := by decide +kernel

private def box12112_22_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram892_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_22_gram893_run0 : Option (Grid 12) := box12112_22_gram893_run0Rows.map Grid.ofRows
private theorem box12112_22_gram893_run0_eq : (box12112_22_gram892_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_22_gram893_run0 := by decide +kernel

private theorem box12112_22_gram893_run : box12112_22_gram892_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_22_gram893_run0 :=
  box12112_22_gram893_run0_eq

private def box12112_22_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram893_run0 0 0 3 6 (42124539886282) false).map Grid.toRows)
private def box12112_22_gram893_left : Option (Grid 12) := box12112_22_gram893_leftRows.map Grid.ofRows
private theorem box12112_22_gram893_left_eq : splitChild? row12112Orientation.signs box12112_22_gram893_run0 0 0 3 6 (42124539886282) false = box12112_22_gram893_left := by decide +kernel

private def box12112_22_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram893_run0 0 0 3 6 (42124539886282) true).map Grid.toRows)
private def box12112_22_gram893_right : Option (Grid 12) := box12112_22_gram893_rightRows.map Grid.ofRows
private theorem box12112_22_gram893_right_eq : splitChild? row12112Orientation.signs box12112_22_gram893_run0 0 0 3 6 (42124539886282) true = box12112_22_gram893_right := by decide +kernel

private theorem box12112_22_gram894_run : box12112_22_gram893_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram893_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram893_left

private def box12112_22_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram893_left 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram894_left : Option (Grid 12) := box12112_22_gram894_leftRows.map Grid.ofRows
private theorem box12112_22_gram894_left_eq : splitChild? row12112Orientation.signs box12112_22_gram893_left 0 0 2 8 (-93948630028777) false = box12112_22_gram894_left := by decide +kernel

private def box12112_22_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram893_left 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram894_right : Option (Grid 12) := box12112_22_gram894_rightRows.map Grid.ofRows
private theorem box12112_22_gram894_right_eq : splitChild? row12112Orientation.signs box12112_22_gram893_left 0 0 2 8 (-93948630028777) true = box12112_22_gram894_right := by decide +kernel

private def box12112_22_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram894_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_22_gram895_run0 : Option (Grid 12) := box12112_22_gram895_run0Rows.map Grid.ofRows
private theorem box12112_22_gram895_run0_eq : (box12112_22_gram894_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_22_gram895_run0 := by decide +kernel

private theorem box12112_22_gram895_run : box12112_22_gram894_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_22_gram895_run0 :=
  box12112_22_gram895_run0_eq

private def box12112_22_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram895_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram895_left : Option (Grid 12) := box12112_22_gram895_leftRows.map Grid.ofRows
private theorem box12112_22_gram895_left_eq : splitChild? row12112Orientation.signs box12112_22_gram895_run0 0 0 3 6 (30273693016142) false = box12112_22_gram895_left := by decide +kernel

private def box12112_22_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram895_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram895_right : Option (Grid 12) := box12112_22_gram895_rightRows.map Grid.ofRows
private theorem box12112_22_gram895_right_eq : splitChild? row12112Orientation.signs box12112_22_gram895_run0 0 0 3 6 (30273693016142) true = box12112_22_gram895_right := by decide +kernel

private def box12112_22_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram895_left.bind (run row12112Orientation.signs 10 0x8690927190719183867370639362906276326032))).map Grid.toRows)
private def box12112_22_gram896_run0 : Option (Grid 12) := box12112_22_gram896_run0Rows.map Grid.ofRows
private theorem box12112_22_gram896_run0_eq : (box12112_22_gram895_left.bind (run row12112Orientation.signs 10 0x8690927190719183867370639362906276326032)) = box12112_22_gram896_run0 := by decide +kernel

private theorem box12112_22_gram896_run : box12112_22_gram895_left.bind (run row12112Orientation.signs 10 0x8690927190719183867370639362906276326032) = box12112_22_gram896_run0 :=
  box12112_22_gram896_run0_eq

private def box12112_22_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram896_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram896_left : Option (Grid 12) := box12112_22_gram896_leftRows.map Grid.ofRows
private theorem box12112_22_gram896_left_eq : splitChild? row12112Orientation.signs box12112_22_gram896_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram896_left := by decide +kernel

private def box12112_22_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram896_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram896_right : Option (Grid 12) := box12112_22_gram896_rightRows.map Grid.ofRows
private theorem box12112_22_gram896_right_eq : splitChild? row12112Orientation.signs box12112_22_gram896_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram896_right := by decide +kernel

private def box12112_22_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram896_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132))).map Grid.toRows)
private def box12112_22_gram897_run0 : Option (Grid 12) := box12112_22_gram897_run0Rows.map Grid.ofRows
private theorem box12112_22_gram897_run0_eq : (box12112_22_gram896_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132)) = box12112_22_gram897_run0 := by decide +kernel

private theorem box12112_22_gram897_run : box12112_22_gram896_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132) = box12112_22_gram897_run0 :=
  box12112_22_gram897_run0_eq

def box12112_22_gram897 : Tree 12 := .close 9 0x986286329271829692867283918386328132
private theorem box12112_22_gram897_checked : box12112_22_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram896_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram897_run (by decide +kernel)

private theorem box12112_22_gram898_run : box12112_22_gram896_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram896_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram896_right

private def box12112_22_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram896_right 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram898_left : Option (Grid 12) := box12112_22_gram898_leftRows.map Grid.ofRows
private theorem box12112_22_gram898_left_eq : splitChild? row12112Orientation.signs box12112_22_gram896_right 0 0 2 3 (96191668248109) false = box12112_22_gram898_left := by decide +kernel

private def box12112_22_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram896_right 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram898_right : Option (Grid 12) := box12112_22_gram898_rightRows.map Grid.ofRows
private theorem box12112_22_gram898_right_eq : splitChild? row12112Orientation.signs box12112_22_gram896_right 0 0 2 3 (96191668248109) true = box12112_22_gram898_right := by decide +kernel

private def box12112_22_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram898_left.bind (run row12112Orientation.signs 10 0x6194643040314321439191839362813261322130))).map Grid.toRows)
private def box12112_22_gram899_run0 : Option (Grid 12) := box12112_22_gram899_run0Rows.map Grid.ofRows
private theorem box12112_22_gram899_run0_eq : (box12112_22_gram898_left.bind (run row12112Orientation.signs 10 0x6194643040314321439191839362813261322130)) = box12112_22_gram899_run0 := by decide +kernel

private theorem box12112_22_gram899_run : box12112_22_gram898_left.bind (run row12112Orientation.signs 10 0x6194643040314321439191839362813261322130) = box12112_22_gram899_run0 :=
  box12112_22_gram899_run0_eq

def box12112_22_gram899 : Tree 12 := .close 10 0x6194643040314321439191839362813261322130
private theorem box12112_22_gram899_checked : box12112_22_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram898_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram899_run (by decide +kernel)

private def box12112_22_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram898_right.bind (run row12112Orientation.signs 14 0x80969062603290713210928691837183706386327632813260322130))).map Grid.toRows)
private def box12112_22_gram900_run0 : Option (Grid 12) := box12112_22_gram900_run0Rows.map Grid.ofRows
private theorem box12112_22_gram900_run0_eq : (box12112_22_gram898_right.bind (run row12112Orientation.signs 14 0x80969062603290713210928691837183706386327632813260322130)) = box12112_22_gram900_run0 := by decide +kernel

private theorem box12112_22_gram900_run : box12112_22_gram898_right.bind (run row12112Orientation.signs 14 0x80969062603290713210928691837183706386327632813260322130) = box12112_22_gram900_run0 :=
  box12112_22_gram900_run0_eq

def box12112_22_gram900 : Tree 12 := .close 14 0x80969062603290713210928691837183706386327632813260322130
private theorem box12112_22_gram900_checked : box12112_22_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram898_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram900_run (by decide +kernel)

def box12112_22_gram898 : Tree 12 := .split 0 0x0 2 3 (96191668248109) box12112_22_gram899 box12112_22_gram900
private theorem box12112_22_gram898_checked : box12112_22_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram896_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram898_run box12112_22_gram898_left_eq box12112_22_gram898_right_eq box12112_22_gram899_checked box12112_22_gram900_checked

def box12112_22_gram896 : Tree 12 := .split 10 0x8690927190719183867370639362906276326032 2 8 (-105357406632723) box12112_22_gram897 box12112_22_gram898
private theorem box12112_22_gram896_checked : box12112_22_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram895_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram896_run box12112_22_gram896_left_eq box12112_22_gram896_right_eq box12112_22_gram897_checked box12112_22_gram898_checked

private def box12112_22_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram895_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_22_gram901_run0 : Option (Grid 12) := box12112_22_gram901_run0Rows.map Grid.ofRows
private theorem box12112_22_gram901_run0_eq : (box12112_22_gram895_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_22_gram901_run0 := by decide +kernel

private theorem box12112_22_gram901_run : box12112_22_gram895_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_22_gram901_run0 :=
  box12112_22_gram901_run0_eq

private def box12112_22_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram901_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram901_left : Option (Grid 12) := box12112_22_gram901_leftRows.map Grid.ofRows
private theorem box12112_22_gram901_left_eq : splitChild? row12112Orientation.signs box12112_22_gram901_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram901_left := by decide +kernel

private def box12112_22_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram901_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram901_right : Option (Grid 12) := box12112_22_gram901_rightRows.map Grid.ofRows
private theorem box12112_22_gram901_right_eq : splitChild? row12112Orientation.signs box12112_22_gram901_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram901_right := by decide +kernel

private def box12112_22_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram901_left.bind (run row12112Orientation.signs 12 0x819681939183869293829362927192867283918386328132))).map Grid.toRows)
private def box12112_22_gram902_run0 : Option (Grid 12) := box12112_22_gram902_run0Rows.map Grid.ofRows
private theorem box12112_22_gram902_run0_eq : (box12112_22_gram901_left.bind (run row12112Orientation.signs 12 0x819681939183869293829362927192867283918386328132)) = box12112_22_gram902_run0 := by decide +kernel

private theorem box12112_22_gram902_run : box12112_22_gram901_left.bind (run row12112Orientation.signs 12 0x819681939183869293829362927192867283918386328132) = box12112_22_gram902_run0 :=
  box12112_22_gram902_run0_eq

def box12112_22_gram902 : Tree 12 := .close 12 0x819681939183869293829362927192867283918386328132
private theorem box12112_22_gram902_checked : box12112_22_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram901_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram902_run (by decide +kernel)

private theorem box12112_22_gram903_run : box12112_22_gram901_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram901_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram901_right

private def box12112_22_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram901_right 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram903_left : Option (Grid 12) := box12112_22_gram903_leftRows.map Grid.ofRows
private theorem box12112_22_gram903_left_eq : splitChild? row12112Orientation.signs box12112_22_gram901_right 0 0 2 3 (96191668248109) false = box12112_22_gram903_left := by decide +kernel

private def box12112_22_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram901_right 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram903_right : Option (Grid 12) := box12112_22_gram903_rightRows.map Grid.ofRows
private theorem box12112_22_gram903_right_eq : splitChild? row12112Orientation.signs box12112_22_gram901_right 0 0 2 3 (96191668248109) true = box12112_22_gram903_right := by decide +kernel

private def box12112_22_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram903_left.bind (run row12112Orientation.signs 10 0x6194643043214391918393628132613260322130))).map Grid.toRows)
private def box12112_22_gram904_run0 : Option (Grid 12) := box12112_22_gram904_run0Rows.map Grid.ofRows
private theorem box12112_22_gram904_run0_eq : (box12112_22_gram903_left.bind (run row12112Orientation.signs 10 0x6194643043214391918393628132613260322130)) = box12112_22_gram904_run0 := by decide +kernel

private theorem box12112_22_gram904_run : box12112_22_gram903_left.bind (run row12112Orientation.signs 10 0x6194643043214391918393628132613260322130) = box12112_22_gram904_run0 :=
  box12112_22_gram904_run0_eq

def box12112_22_gram904 : Tree 12 := .close 10 0x6194643043214391918393628132613260322130
private theorem box12112_22_gram904_checked : box12112_22_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram903_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram904_run (by decide +kernel)

private def box12112_22_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram903_right.bind (run row12112Orientation.signs 26 0x96416430619491834063936264328132613260324031432142103210928686324391425186902130321091838132513260322130))).map Grid.toRows)
private def box12112_22_gram905_run0 : Option (Grid 12) := box12112_22_gram905_run0Rows.map Grid.ofRows
private theorem box12112_22_gram905_run0_eq : (box12112_22_gram903_right.bind (run row12112Orientation.signs 26 0x96416430619491834063936264328132613260324031432142103210928686324391425186902130321091838132513260322130)) = box12112_22_gram905_run0 := by decide +kernel

private theorem box12112_22_gram905_run : box12112_22_gram903_right.bind (run row12112Orientation.signs 26 0x96416430619491834063936264328132613260324031432142103210928686324391425186902130321091838132513260322130) = box12112_22_gram905_run0 :=
  box12112_22_gram905_run0_eq

def box12112_22_gram905 : Tree 12 := .close 26 0x96416430619491834063936264328132613260324031432142103210928686324391425186902130321091838132513260322130
private theorem box12112_22_gram905_checked : box12112_22_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram903_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram905_run (by decide +kernel)

def box12112_22_gram903 : Tree 12 := .split 0 0x0 2 3 (96191668248109) box12112_22_gram904 box12112_22_gram905
private theorem box12112_22_gram903_checked : box12112_22_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram901_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram903_run box12112_22_gram903_left_eq box12112_22_gram903_right_eq box12112_22_gram904_checked box12112_22_gram905_checked

def box12112_22_gram901 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-105357406632723) box12112_22_gram902 box12112_22_gram903
private theorem box12112_22_gram901_checked : box12112_22_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram895_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram901_run box12112_22_gram901_left_eq box12112_22_gram901_right_eq box12112_22_gram902_checked box12112_22_gram903_checked

def box12112_22_gram895 : Tree 12 := .split 3 0x927172838132 3 6 (30273693016142) box12112_22_gram896 box12112_22_gram901
private theorem box12112_22_gram895_checked : box12112_22_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram894_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram895_run box12112_22_gram895_left_eq box12112_22_gram895_right_eq box12112_22_gram896_checked box12112_22_gram901_checked

private def box12112_22_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram894_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_22_gram906_run0 : Option (Grid 12) := box12112_22_gram906_run0Rows.map Grid.ofRows
private theorem box12112_22_gram906_run0_eq : (box12112_22_gram894_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram906_run0 := by decide +kernel

private theorem box12112_22_gram906_run : box12112_22_gram894_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram906_run0 :=
  box12112_22_gram906_run0_eq

private def box12112_22_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram906_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram906_left : Option (Grid 12) := box12112_22_gram906_leftRows.map Grid.ofRows
private theorem box12112_22_gram906_left_eq : splitChild? row12112Orientation.signs box12112_22_gram906_run0 0 0 3 6 (30273693016142) false = box12112_22_gram906_left := by decide +kernel

private def box12112_22_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram906_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram906_right : Option (Grid 12) := box12112_22_gram906_rightRows.map Grid.ofRows
private theorem box12112_22_gram906_right_eq : splitChild? row12112Orientation.signs box12112_22_gram906_run0 0 0 3 6 (30273693016142) true = box12112_22_gram906_right := by decide +kernel

private def box12112_22_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram906_left.bind (run row12112Orientation.signs 4 0x7063768361326032))).map Grid.toRows)
private def box12112_22_gram907_run0 : Option (Grid 12) := box12112_22_gram907_run0Rows.map Grid.ofRows
private theorem box12112_22_gram907_run0_eq : (box12112_22_gram906_left.bind (run row12112Orientation.signs 4 0x7063768361326032)) = box12112_22_gram907_run0 := by decide +kernel

private theorem box12112_22_gram907_run : box12112_22_gram906_left.bind (run row12112Orientation.signs 4 0x7063768361326032) = box12112_22_gram907_run0 :=
  box12112_22_gram907_run0_eq

private def box12112_22_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram907_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram907_left : Option (Grid 12) := box12112_22_gram907_leftRows.map Grid.ofRows
private theorem box12112_22_gram907_left_eq : splitChild? row12112Orientation.signs box12112_22_gram907_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram907_left := by decide +kernel

private def box12112_22_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram907_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram907_right : Option (Grid 12) := box12112_22_gram907_rightRows.map Grid.ofRows
private theorem box12112_22_gram907_right_eq : splitChild? row12112Orientation.signs box12112_22_gram907_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram907_right := by decide +kernel

private def box12112_22_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram907_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372867376327283b1627280b2638032))).map Grid.toRows)
private def box12112_22_gram908_run0 : Option (Grid 12) := box12112_22_gram908_run0Rows.map Grid.ofRows
private theorem box12112_22_gram908_run0_eq : (box12112_22_gram907_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372867376327283b1627280b2638032)) = box12112_22_gram908_run0 := by decide +kernel

private theorem box12112_22_gram908_run : box12112_22_gram907_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372867376327283b1627280b2638032) = box12112_22_gram908_run0 :=
  box12112_22_gram908_run0_eq

private def box12112_22_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram908_run0 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram908_left : Option (Grid 12) := box12112_22_gram908_leftRows.map Grid.ofRows
private theorem box12112_22_gram908_left_eq : splitChild? row12112Orientation.signs box12112_22_gram908_run0 0 0 2 3 (96191668248109) false = box12112_22_gram908_left := by decide +kernel

private def box12112_22_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram908_run0 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram908_right : Option (Grid 12) := box12112_22_gram908_rightRows.map Grid.ofRows
private theorem box12112_22_gram908_right_eq : splitChild? row12112Orientation.signs box12112_22_gram908_run0 0 0 2 3 (96191668248109) true = box12112_22_gram908_right := by decide +kernel

private def box12112_22_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram908_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813292712130))).map Grid.toRows)
private def box12112_22_gram909_run0 : Option (Grid 12) := box12112_22_gram909_run0Rows.map Grid.ofRows
private theorem box12112_22_gram909_run0_eq : (box12112_22_gram908_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813292712130)) = box12112_22_gram909_run0 := by decide +kernel

private theorem box12112_22_gram909_run : box12112_22_gram908_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813292712130) = box12112_22_gram909_run0 :=
  box12112_22_gram909_run0_eq

def box12112_22_gram909 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532813292712130
private theorem box12112_22_gram909_checked : box12112_22_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram908_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram909_run (by decide +kernel)

private def box12112_22_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram908_right.bind (run row12112Orientation.signs 14 0x61946483845353829182813261329271432121304310321040212130))).map Grid.toRows)
private def box12112_22_gram910_run0 : Option (Grid 12) := box12112_22_gram910_run0Rows.map Grid.ofRows
private theorem box12112_22_gram910_run0_eq : (box12112_22_gram908_right.bind (run row12112Orientation.signs 14 0x61946483845353829182813261329271432121304310321040212130)) = box12112_22_gram910_run0 := by decide +kernel

private theorem box12112_22_gram910_run : box12112_22_gram908_right.bind (run row12112Orientation.signs 14 0x61946483845353829182813261329271432121304310321040212130) = box12112_22_gram910_run0 :=
  box12112_22_gram910_run0_eq

def box12112_22_gram910 : Tree 12 := .close 14 0x61946483845353829182813261329271432121304310321040212130
private theorem box12112_22_gram910_checked : box12112_22_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram908_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram910_run (by decide +kernel)

def box12112_22_gram908 : Tree 12 := .split 13 0xb263b372b263b372b263b372867376327283b1627280b2638032 2 3 (96191668248109) box12112_22_gram909 box12112_22_gram910
private theorem box12112_22_gram908_checked : box12112_22_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram907_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram908_run box12112_22_gram908_left_eq box12112_22_gram908_right_eq box12112_22_gram909_checked box12112_22_gram910_checked

private def box12112_22_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram907_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132))).map Grid.toRows)
private def box12112_22_gram911_run0 : Option (Grid 12) := box12112_22_gram911_run0Rows.map Grid.ofRows
private theorem box12112_22_gram911_run0_eq : (box12112_22_gram907_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132)) = box12112_22_gram911_run0 := by decide +kernel

private theorem box12112_22_gram911_run : box12112_22_gram907_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132) = box12112_22_gram911_run0 :=
  box12112_22_gram911_run0_eq

def box12112_22_gram911 : Tree 12 := .close 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132
private theorem box12112_22_gram911_checked : box12112_22_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram907_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram911_run (by decide +kernel)

def box12112_22_gram907 : Tree 12 := .split 4 0x7063768361326032 2 8 (-82539853424831) box12112_22_gram908 box12112_22_gram911
private theorem box12112_22_gram907_checked : box12112_22_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram906_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram907_run box12112_22_gram907_left_eq box12112_22_gram907_right_eq box12112_22_gram908_checked box12112_22_gram911_checked

private def box12112_22_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram906_right.bind (run row12112Orientation.signs 5 0x7063b160768361326032))).map Grid.toRows)
private def box12112_22_gram912_run0 : Option (Grid 12) := box12112_22_gram912_run0Rows.map Grid.ofRows
private theorem box12112_22_gram912_run0_eq : (box12112_22_gram906_right.bind (run row12112Orientation.signs 5 0x7063b160768361326032)) = box12112_22_gram912_run0 := by decide +kernel

private theorem box12112_22_gram912_run : box12112_22_gram906_right.bind (run row12112Orientation.signs 5 0x7063b160768361326032) = box12112_22_gram912_run0 :=
  box12112_22_gram912_run0_eq

private def box12112_22_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram912_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram912_left : Option (Grid 12) := box12112_22_gram912_leftRows.map Grid.ofRows
private theorem box12112_22_gram912_left_eq : splitChild? row12112Orientation.signs box12112_22_gram912_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram912_left := by decide +kernel

private def box12112_22_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram912_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram912_right : Option (Grid 12) := box12112_22_gram912_rightRows.map Grid.ofRows
private theorem box12112_22_gram912_right_eq : splitChild? row12112Orientation.signs box12112_22_gram912_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram912_right := by decide +kernel

private def box12112_22_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram912_left.bind (run row12112Orientation.signs 8 0x8673b263b372763272837280b2638032))).map Grid.toRows)
private def box12112_22_gram913_run0 : Option (Grid 12) := box12112_22_gram913_run0Rows.map Grid.ofRows
private theorem box12112_22_gram913_run0_eq : (box12112_22_gram912_left.bind (run row12112Orientation.signs 8 0x8673b263b372763272837280b2638032)) = box12112_22_gram913_run0 := by decide +kernel

private theorem box12112_22_gram913_run : box12112_22_gram912_left.bind (run row12112Orientation.signs 8 0x8673b263b372763272837280b2638032) = box12112_22_gram913_run0 :=
  box12112_22_gram913_run0_eq

private def box12112_22_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram913_run0 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram913_left : Option (Grid 12) := box12112_22_gram913_leftRows.map Grid.ofRows
private theorem box12112_22_gram913_left_eq : splitChild? row12112Orientation.signs box12112_22_gram913_run0 0 0 2 3 (96191668248109) false = box12112_22_gram913_left := by decide +kernel

private def box12112_22_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram913_run0 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram913_right : Option (Grid 12) := box12112_22_gram913_rightRows.map Grid.ofRows
private theorem box12112_22_gram913_right_eq : splitChild? row12112Orientation.signs box12112_22_gram913_run0 0 0 2 3 (96191668248109) true = box12112_22_gram913_right := by decide +kernel

private def box12112_22_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram913_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132513292712130))).map Grid.toRows)
private def box12112_22_gram914_run0 : Option (Grid 12) := box12112_22_gram914_run0Rows.map Grid.ofRows
private theorem box12112_22_gram914_run0_eq : (box12112_22_gram913_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132513292712130)) = box12112_22_gram914_run0 := by decide +kernel

private theorem box12112_22_gram914_run : box12112_22_gram913_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132513292712130) = box12112_22_gram914_run0 :=
  box12112_22_gram914_run0_eq

def box12112_22_gram914 : Tree 12 := .close 18 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132513292712130
private theorem box12112_22_gram914_checked : box12112_22_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram913_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram914_run (by decide +kernel)

private def box12112_22_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram913_right.bind (run row12112Orientation.signs 14 0x61946483918384535382936286328132927143214310321040212130))).map Grid.toRows)
private def box12112_22_gram915_run0 : Option (Grid 12) := box12112_22_gram915_run0Rows.map Grid.ofRows
private theorem box12112_22_gram915_run0_eq : (box12112_22_gram913_right.bind (run row12112Orientation.signs 14 0x61946483918384535382936286328132927143214310321040212130)) = box12112_22_gram915_run0 := by decide +kernel

private theorem box12112_22_gram915_run : box12112_22_gram913_right.bind (run row12112Orientation.signs 14 0x61946483918384535382936286328132927143214310321040212130) = box12112_22_gram915_run0 :=
  box12112_22_gram915_run0_eq

def box12112_22_gram915 : Tree 12 := .close 14 0x61946483918384535382936286328132927143214310321040212130
private theorem box12112_22_gram915_checked : box12112_22_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram913_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram915_run (by decide +kernel)

def box12112_22_gram913 : Tree 12 := .split 8 0x8673b263b372763272837280b2638032 2 3 (96191668248109) box12112_22_gram914 box12112_22_gram915
private theorem box12112_22_gram913_checked : box12112_22_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram912_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram913_run box12112_22_gram913_left_eq box12112_22_gram913_right_eq box12112_22_gram914_checked box12112_22_gram915_checked

private def box12112_22_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram912_right.bind (run row12112Orientation.signs 21 0x643242818461645142518431432164804310549695868465658286324021862042855182865281328032))).map Grid.toRows)
private def box12112_22_gram916_run0 : Option (Grid 12) := box12112_22_gram916_run0Rows.map Grid.ofRows
private theorem box12112_22_gram916_run0_eq : (box12112_22_gram912_right.bind (run row12112Orientation.signs 21 0x643242818461645142518431432164804310549695868465658286324021862042855182865281328032)) = box12112_22_gram916_run0 := by decide +kernel

private theorem box12112_22_gram916_run : box12112_22_gram912_right.bind (run row12112Orientation.signs 21 0x643242818461645142518431432164804310549695868465658286324021862042855182865281328032) = box12112_22_gram916_run0 :=
  box12112_22_gram916_run0_eq

def box12112_22_gram916 : Tree 12 := .close 21 0x643242818461645142518431432164804310549695868465658286324021862042855182865281328032
private theorem box12112_22_gram916_checked : box12112_22_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram912_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram916_run (by decide +kernel)

def box12112_22_gram912 : Tree 12 := .split 5 0x7063b160768361326032 2 8 (-82539853424831) box12112_22_gram913 box12112_22_gram916
private theorem box12112_22_gram912_checked : box12112_22_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram906_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram912_run box12112_22_gram912_left_eq box12112_22_gram912_right_eq box12112_22_gram913_checked box12112_22_gram916_checked

def box12112_22_gram906 : Tree 12 := .split 1 0x4285 3 6 (30273693016142) box12112_22_gram907 box12112_22_gram912
private theorem box12112_22_gram906_checked : box12112_22_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram894_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram906_run box12112_22_gram906_left_eq box12112_22_gram906_right_eq box12112_22_gram907_checked box12112_22_gram912_checked

def box12112_22_gram894 : Tree 12 := .split 0 0x0 2 8 (-93948630028777) box12112_22_gram895 box12112_22_gram906
private theorem box12112_22_gram894_checked : box12112_22_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram893_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram894_run box12112_22_gram894_left_eq box12112_22_gram894_right_eq box12112_22_gram895_checked box12112_22_gram906_checked

private def box12112_22_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram893_right.bind (run row12112Orientation.signs 5 0x91639362927176836132))).map Grid.toRows)
private def box12112_22_gram917_run0 : Option (Grid 12) := box12112_22_gram917_run0Rows.map Grid.ofRows
private theorem box12112_22_gram917_run0_eq : (box12112_22_gram893_right.bind (run row12112Orientation.signs 5 0x91639362927176836132)) = box12112_22_gram917_run0 := by decide +kernel

private theorem box12112_22_gram917_run : box12112_22_gram893_right.bind (run row12112Orientation.signs 5 0x91639362927176836132) = box12112_22_gram917_run0 :=
  box12112_22_gram917_run0_eq

private def box12112_22_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram917_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram917_left : Option (Grid 12) := box12112_22_gram917_leftRows.map Grid.ofRows
private theorem box12112_22_gram917_left_eq : splitChild? row12112Orientation.signs box12112_22_gram917_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram917_left := by decide +kernel

private def box12112_22_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram917_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram917_right : Option (Grid 12) := box12112_22_gram917_rightRows.map Grid.ofRows
private theorem box12112_22_gram917_right_eq : splitChild? row12112Orientation.signs box12112_22_gram917_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram917_right := by decide +kernel

private def box12112_22_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram917_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_22_gram918_run0 : Option (Grid 12) := box12112_22_gram918_run0Rows.map Grid.ofRows
private theorem box12112_22_gram918_run0_eq : (box12112_22_gram917_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_22_gram918_run0 := by decide +kernel

private theorem box12112_22_gram918_run : box12112_22_gram917_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_22_gram918_run0 :=
  box12112_22_gram918_run0_eq

private def box12112_22_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram918_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram918_left : Option (Grid 12) := box12112_22_gram918_leftRows.map Grid.ofRows
private theorem box12112_22_gram918_left_eq : splitChild? row12112Orientation.signs box12112_22_gram918_run0 0 0 3 6 (53975386756422) false = box12112_22_gram918_left := by decide +kernel

private def box12112_22_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram918_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram918_right : Option (Grid 12) := box12112_22_gram918_rightRows.map Grid.ofRows
private theorem box12112_22_gram918_right_eq : splitChild? row12112Orientation.signs box12112_22_gram918_run0 0 0 3 6 (53975386756422) true = box12112_22_gram918_right := by decide +kernel

private def box12112_22_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram918_left.bind (run row12112Orientation.signs 3 0x936292716132))).map Grid.toRows)
private def box12112_22_gram919_run0 : Option (Grid 12) := box12112_22_gram919_run0Rows.map Grid.ofRows
private theorem box12112_22_gram919_run0_eq : (box12112_22_gram918_left.bind (run row12112Orientation.signs 3 0x936292716132)) = box12112_22_gram919_run0 := by decide +kernel

private theorem box12112_22_gram919_run : box12112_22_gram918_left.bind (run row12112Orientation.signs 3 0x936292716132) = box12112_22_gram919_run0 :=
  box12112_22_gram919_run0_eq

private def box12112_22_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram919_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram919_left : Option (Grid 12) := box12112_22_gram919_leftRows.map Grid.ofRows
private theorem box12112_22_gram919_left_eq : splitChild? row12112Orientation.signs box12112_22_gram919_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram919_left := by decide +kernel

private def box12112_22_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram919_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram919_right : Option (Grid 12) := box12112_22_gram919_rightRows.map Grid.ofRows
private theorem box12112_22_gram919_right_eq : splitChild? row12112Orientation.signs box12112_22_gram919_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram919_right := by decide +kernel

private def box12112_22_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram919_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_22_gram920_run0 : Option (Grid 12) := box12112_22_gram920_run0Rows.map Grid.ofRows
private theorem box12112_22_gram920_run0_eq : (box12112_22_gram919_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_22_gram920_run0 := by decide +kernel

private theorem box12112_22_gram920_run : box12112_22_gram919_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_22_gram920_run0 :=
  box12112_22_gram920_run0_eq

def box12112_22_gram920 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_22_gram920_checked : box12112_22_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram919_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram920_run (by decide +kernel)

private theorem box12112_22_gram921_run : box12112_22_gram919_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram919_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram919_right

private def box12112_22_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram919_right 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram921_left : Option (Grid 12) := box12112_22_gram921_leftRows.map Grid.ofRows
private theorem box12112_22_gram921_left_eq : splitChild? row12112Orientation.signs box12112_22_gram919_right 0 0 2 3 (96191668248109) false = box12112_22_gram921_left := by decide +kernel

private def box12112_22_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram919_right 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram921_right : Option (Grid 12) := box12112_22_gram921_rightRows.map Grid.ofRows
private theorem box12112_22_gram921_right_eq : splitChild? row12112Orientation.signs box12112_22_gram919_right 0 0 2 3 (96191668248109) true = box12112_22_gram921_right := by decide +kernel

private def box12112_22_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram921_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132))).map Grid.toRows)
private def box12112_22_gram922_run0 : Option (Grid 12) := box12112_22_gram922_run0Rows.map Grid.ofRows
private theorem box12112_22_gram922_run0_eq : (box12112_22_gram921_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132)) = box12112_22_gram922_run0 := by decide +kernel

private theorem box12112_22_gram922_run : box12112_22_gram921_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132) = box12112_22_gram922_run0 :=
  box12112_22_gram922_run0_eq

def box12112_22_gram922 : Tree 12 := .close 8 0x61946430403143214391918393628132
private theorem box12112_22_gram922_checked : box12112_22_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram921_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram922_run (by decide +kernel)

private def box12112_22_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram921_right.bind (run row12112Orientation.signs 17 0x91646132643021304310406340314321421032106032439142539362916261322130))).map Grid.toRows)
private def box12112_22_gram923_run0 : Option (Grid 12) := box12112_22_gram923_run0Rows.map Grid.ofRows
private theorem box12112_22_gram923_run0_eq : (box12112_22_gram921_right.bind (run row12112Orientation.signs 17 0x91646132643021304310406340314321421032106032439142539362916261322130)) = box12112_22_gram923_run0 := by decide +kernel

private theorem box12112_22_gram923_run : box12112_22_gram921_right.bind (run row12112Orientation.signs 17 0x91646132643021304310406340314321421032106032439142539362916261322130) = box12112_22_gram923_run0 :=
  box12112_22_gram923_run0_eq

def box12112_22_gram923 : Tree 12 := .close 17 0x91646132643021304310406340314321421032106032439142539362916261322130
private theorem box12112_22_gram923_checked : box12112_22_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram921_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram923_run (by decide +kernel)

def box12112_22_gram921 : Tree 12 := .split 0 0x0 2 3 (96191668248109) box12112_22_gram922 box12112_22_gram923
private theorem box12112_22_gram921_checked : box12112_22_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram919_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram921_run box12112_22_gram921_left_eq box12112_22_gram921_right_eq box12112_22_gram922_checked box12112_22_gram923_checked

def box12112_22_gram919 : Tree 12 := .split 3 0x936292716132 2 8 (-105357406632723) box12112_22_gram920 box12112_22_gram921
private theorem box12112_22_gram919_checked : box12112_22_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram918_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram919_run box12112_22_gram919_left_eq box12112_22_gram919_right_eq box12112_22_gram920_checked box12112_22_gram921_checked

private def box12112_22_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram918_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032))).map Grid.toRows)
private def box12112_22_gram924_run0 : Option (Grid 12) := box12112_22_gram924_run0Rows.map Grid.ofRows
private theorem box12112_22_gram924_run0_eq : (box12112_22_gram918_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032)) = box12112_22_gram924_run0 := by decide +kernel

private theorem box12112_22_gram924_run : box12112_22_gram918_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032) = box12112_22_gram924_run0 :=
  box12112_22_gram924_run0_eq

private def box12112_22_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram924_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram924_left : Option (Grid 12) := box12112_22_gram924_leftRows.map Grid.ofRows
private theorem box12112_22_gram924_left_eq : splitChild? row12112Orientation.signs box12112_22_gram924_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram924_left := by decide +kernel

private def box12112_22_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram924_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram924_right : Option (Grid 12) := box12112_22_gram924_rightRows.map Grid.ofRows
private theorem box12112_22_gram924_right_eq : splitChild? row12112Orientation.signs box12112_22_gram924_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram924_right := by decide +kernel

private def box12112_22_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram924_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132))).map Grid.toRows)
private def box12112_22_gram925_run0 : Option (Grid 12) := box12112_22_gram925_run0Rows.map Grid.ofRows
private theorem box12112_22_gram925_run0_eq : (box12112_22_gram924_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132)) = box12112_22_gram925_run0 := by decide +kernel

private theorem box12112_22_gram925_run : box12112_22_gram924_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132) = box12112_22_gram925_run0 :=
  box12112_22_gram925_run0_eq

def box12112_22_gram925 : Tree 12 := .close 8 0x61946430406340314321439191838132
private theorem box12112_22_gram925_checked : box12112_22_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram924_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram925_run (by decide +kernel)

private theorem box12112_22_gram926_run : box12112_22_gram924_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram924_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram924_right

private def box12112_22_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram924_right 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram926_left : Option (Grid 12) := box12112_22_gram926_leftRows.map Grid.ofRows
private theorem box12112_22_gram926_left_eq : splitChild? row12112Orientation.signs box12112_22_gram924_right 0 0 2 3 (96191668248109) false = box12112_22_gram926_left := by decide +kernel

private def box12112_22_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram924_right 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram926_right : Option (Grid 12) := box12112_22_gram926_rightRows.map Grid.ofRows
private theorem box12112_22_gram926_right_eq : splitChild? row12112Orientation.signs box12112_22_gram924_right 0 0 2 3 (96191668248109) true = box12112_22_gram926_right := by decide +kernel

private def box12112_22_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram926_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132))).map Grid.toRows)
private def box12112_22_gram927_run0 : Option (Grid 12) := box12112_22_gram927_run0Rows.map Grid.ofRows
private theorem box12112_22_gram927_run0_eq : (box12112_22_gram926_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132)) = box12112_22_gram927_run0 := by decide +kernel

private theorem box12112_22_gram927_run : box12112_22_gram926_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132) = box12112_22_gram927_run0 :=
  box12112_22_gram927_run0_eq

def box12112_22_gram927 : Tree 12 := .close 7 0x6194643040314321439191626132
private theorem box12112_22_gram927_checked : box12112_22_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram926_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram927_run (by decide +kernel)

private def box12112_22_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram926_right.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132))).map Grid.toRows)
private def box12112_22_gram928_run0 : Option (Grid 12) := box12112_22_gram928_run0Rows.map Grid.ofRows
private theorem box12112_22_gram928_run0_eq : (box12112_22_gram926_right.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132)) = box12112_22_gram928_run0 := by decide +kernel

private theorem box12112_22_gram928_run : box12112_22_gram926_right.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132) = box12112_22_gram928_run0 :=
  box12112_22_gram928_run0_eq

def box12112_22_gram928 : Tree 12 := .close 7 0x6194643040314321439191626132
private theorem box12112_22_gram928_checked : box12112_22_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram928_run (by decide +kernel)

def box12112_22_gram926 : Tree 12 := .split 0 0x0 2 3 (96191668248109) box12112_22_gram927 box12112_22_gram928
private theorem box12112_22_gram926_checked : box12112_22_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram926_run box12112_22_gram926_left_eq box12112_22_gram926_right_eq box12112_22_gram927_checked box12112_22_gram928_checked

def box12112_22_gram924 : Tree 12 := .split 8 0x42104031439193629271916261326032 2 8 (-105357406632723) box12112_22_gram925 box12112_22_gram926
private theorem box12112_22_gram924_checked : box12112_22_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram918_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram924_run box12112_22_gram924_left_eq box12112_22_gram924_right_eq box12112_22_gram925_checked box12112_22_gram926_checked

def box12112_22_gram918 : Tree 12 := .split 1 0x7283 3 6 (53975386756422) box12112_22_gram919 box12112_22_gram924
private theorem box12112_22_gram918_checked : box12112_22_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram917_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram918_run box12112_22_gram918_left_eq box12112_22_gram918_right_eq box12112_22_gram919_checked box12112_22_gram924_checked

private def box12112_22_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram917_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_22_gram929_run0 : Option (Grid 12) := box12112_22_gram929_run0Rows.map Grid.ofRows
private theorem box12112_22_gram929_run0_eq : (box12112_22_gram917_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram929_run0 := by decide +kernel

private theorem box12112_22_gram929_run : box12112_22_gram917_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram929_run0 :=
  box12112_22_gram929_run0_eq

private def box12112_22_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram929_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram929_left : Option (Grid 12) := box12112_22_gram929_leftRows.map Grid.ofRows
private theorem box12112_22_gram929_left_eq : splitChild? row12112Orientation.signs box12112_22_gram929_run0 0 0 3 6 (53975386756422) false = box12112_22_gram929_left := by decide +kernel

private def box12112_22_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram929_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram929_right : Option (Grid 12) := box12112_22_gram929_rightRows.map Grid.ofRows
private theorem box12112_22_gram929_right_eq : splitChild? row12112Orientation.signs box12112_22_gram929_run0 0 0 3 6 (53975386756422) true = box12112_22_gram929_right := by decide +kernel

private def box12112_22_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram929_left.bind (run row12112Orientation.signs 9 0x8632867376327283728070637683b1636032))).map Grid.toRows)
private def box12112_22_gram930_run0 : Option (Grid 12) := box12112_22_gram930_run0Rows.map Grid.ofRows
private theorem box12112_22_gram930_run0_eq : (box12112_22_gram929_left.bind (run row12112Orientation.signs 9 0x8632867376327283728070637683b1636032)) = box12112_22_gram930_run0 := by decide +kernel

private theorem box12112_22_gram930_run : box12112_22_gram929_left.bind (run row12112Orientation.signs 9 0x8632867376327283728070637683b1636032) = box12112_22_gram930_run0 :=
  box12112_22_gram930_run0_eq

private def box12112_22_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram930_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram930_left : Option (Grid 12) := box12112_22_gram930_leftRows.map Grid.ofRows
private theorem box12112_22_gram930_left_eq : splitChild? row12112Orientation.signs box12112_22_gram930_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram930_left := by decide +kernel

private def box12112_22_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram930_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram930_right : Option (Grid 12) := box12112_22_gram930_rightRows.map Grid.ofRows
private theorem box12112_22_gram930_right_eq : splitChild? row12112Orientation.signs box12112_22_gram930_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram930_right := by decide +kernel

private def box12112_22_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram930_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37253867283b2636582))).map Grid.toRows)
private def box12112_22_gram931_run0 : Option (Grid 12) := box12112_22_gram931_run0Rows.map Grid.ofRows
private theorem box12112_22_gram931_run0_eq : (box12112_22_gram930_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37253867283b2636582)) = box12112_22_gram931_run0 := by decide +kernel

private theorem box12112_22_gram931_run : box12112_22_gram930_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37253867283b2636582) = box12112_22_gram931_run0 :=
  box12112_22_gram931_run0_eq

private def box12112_22_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram931_run0 0 0 2 3 (96191668248109) false).map Grid.toRows)
private def box12112_22_gram931_left : Option (Grid 12) := box12112_22_gram931_leftRows.map Grid.ofRows
private theorem box12112_22_gram931_left_eq : splitChild? row12112Orientation.signs box12112_22_gram931_run0 0 0 2 3 (96191668248109) false = box12112_22_gram931_left := by decide +kernel

private def box12112_22_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram931_run0 0 0 2 3 (96191668248109) true).map Grid.toRows)
private def box12112_22_gram931_right : Option (Grid 12) := box12112_22_gram931_rightRows.map Grid.ofRows
private theorem box12112_22_gram931_right_eq : splitChild? row12112Orientation.signs box12112_22_gram931_run0 0 0 2 3 (96191668248109) true = box12112_22_gram931_right := by decide +kernel

private def box12112_22_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram931_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563658253825182b372b1729162863281327132613292712130))).map Grid.toRows)
private def box12112_22_gram932_run0 : Option (Grid 12) := box12112_22_gram932_run0Rows.map Grid.ofRows
private theorem box12112_22_gram932_run0_eq : (box12112_22_gram931_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563658253825182b372b1729162863281327132613292712130)) = box12112_22_gram932_run0 := by decide +kernel

private theorem box12112_22_gram932_run : box12112_22_gram931_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563658253825182b372b1729162863281327132613292712130) = box12112_22_gram932_run0 :=
  box12112_22_gram932_run0_eq

def box12112_22_gram932 : Tree 12 := .close 15 0xb1a5a194b563658253825182b372b1729162863281327132613292712130
private theorem box12112_22_gram932_checked : box12112_22_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram931_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram932_run (by decide +kernel)

private def box12112_22_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram931_right.bind (run row12112Orientation.signs 32 0x905454b3b56343b25382b3726532b432956154614321213043104210321051bab1a5a1947283b563b26353825182b372b172916265328132713261325132927140212130))).map Grid.toRows)
private def box12112_22_gram933_run0 : Option (Grid 12) := box12112_22_gram933_run0Rows.map Grid.ofRows
private theorem box12112_22_gram933_run0_eq : (box12112_22_gram931_right.bind (run row12112Orientation.signs 32 0x905454b3b56343b25382b3726532b432956154614321213043104210321051bab1a5a1947283b563b26353825182b372b172916265328132713261325132927140212130)) = box12112_22_gram933_run0 := by decide +kernel

private def box12112_22_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram933_run0.bind (run row12112Orientation.signs 2 0x905454b3))).map Grid.toRows)
private def box12112_22_gram933_run32 : Option (Grid 12) := box12112_22_gram933_run32Rows.map Grid.ofRows
private theorem box12112_22_gram933_run32_eq : (box12112_22_gram933_run0.bind (run row12112Orientation.signs 2 0x905454b3)) = box12112_22_gram933_run32 := by decide +kernel

private theorem box12112_22_gram933_run : box12112_22_gram931_right.bind (run row12112Orientation.signs 34 0x905454b3b56343b25382b3726532b432956154614321213043104210321051bab1a5a1947283b563b26353825182b372b172916265328132713261325132927140212130) = box12112_22_gram933_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x905454b3b56343b25382b3726532b432956154614321213043104210321051bab1a5a1947283b563b26353825182b372b172916265328132713261325132927140212130 box12112_22_gram933_run0_eq (box12112_22_gram933_run32_eq)

def box12112_22_gram933 : Tree 12 := .close 34 0x905454b3b56343b25382b3726532b432956154614321213043104210321051bab1a5a1947283b563b26353825182b372b172916265328132713261325132927140212130
private theorem box12112_22_gram933_checked : box12112_22_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram933_run (by decide +kernel)

def box12112_22_gram931 : Tree 12 := .split 10 0xb263b372b263b372b263b37253867283b2636582 2 3 (96191668248109) box12112_22_gram932 box12112_22_gram933
private theorem box12112_22_gram931_checked : box12112_22_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram931_run box12112_22_gram931_left_eq box12112_22_gram931_right_eq box12112_22_gram932_checked box12112_22_gram933_checked

private def box12112_22_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram930_right.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465816365826182518286328132))).map Grid.toRows)
private def box12112_22_gram934_run0 : Option (Grid 12) := box12112_22_gram934_run0Rows.map Grid.ofRows
private theorem box12112_22_gram934_run0_eq : (box12112_22_gram930_right.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465816365826182518286328132)) = box12112_22_gram934_run0 := by decide +kernel

private theorem box12112_22_gram934_run : box12112_22_gram930_right.bind (run row12112Orientation.signs 15 0x543243814281846154614251549695868465816365826182518286328132) = box12112_22_gram934_run0 :=
  box12112_22_gram934_run0_eq

def box12112_22_gram934 : Tree 12 := .close 15 0x543243814281846154614251549695868465816365826182518286328132
private theorem box12112_22_gram934_checked : box12112_22_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram930_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram934_run (by decide +kernel)

def box12112_22_gram930 : Tree 12 := .split 9 0x8632867376327283728070637683b1636032 2 8 (-82539853424831) box12112_22_gram931 box12112_22_gram934
private theorem box12112_22_gram930_checked : box12112_22_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram929_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram930_run box12112_22_gram930_left_eq box12112_22_gram930_right_eq box12112_22_gram931_checked box12112_22_gram934_checked

private def box12112_22_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram929_right.bind (run row12112Orientation.signs 32 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b372916265324391403153869286b26380636582b3729362863281324391927186738173b263b3729362763271329271728372639162927172807683b2637263706361326032))).map Grid.toRows)
private def box12112_22_gram935_run0 : Option (Grid 12) := box12112_22_gram935_run0Rows.map Grid.ofRows
private theorem box12112_22_gram935_run0_eq : (box12112_22_gram929_right.bind (run row12112Orientation.signs 32 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b372916265324391403153869286b26380636582b3729362863281324391927186738173b263b3729362763271329271728372639162927172807683b2637263706361326032)) = box12112_22_gram935_run0 := by decide +kernel

private def box12112_22_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram935_run0.bind (run row12112Orientation.signs 23 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b37291626532))).map Grid.toRows)
private def box12112_22_gram935_run32 : Option (Grid 12) := box12112_22_gram935_run32Rows.map Grid.ofRows
private theorem box12112_22_gram935_run32_eq : (box12112_22_gram935_run0.bind (run row12112Orientation.signs 23 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b37291626532)) = box12112_22_gram935_run32 := by decide +kernel

private theorem box12112_22_gram935_run : box12112_22_gram929_right.bind (run row12112Orientation.signs 55 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b372916265324391403153869286b26380636582b3729362863281324391927186738173b263b3729362763271329271728372639162927172807683b2637263706361326032) = box12112_22_gram935_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b372916265324391403153869286b26380636582b3729362863281324391927186738173b263b3729362763271329271728372639162927172807683b2637263706361326032 box12112_22_gram935_run0_eq (box12112_22_gram935_run32_eq)

def box12112_22_gram935 : Tree 12 := .close 55 0x84218460643042304310429664834063845343b240314321421043b2b3724391403142105386b263b372916265324391403153869286b26380636582b3729362863281324391927186738173b263b3729362763271329271728372639162927172807683b2637263706361326032
private theorem box12112_22_gram935_checked : box12112_22_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram929_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram935_run (by decide +kernel)

def box12112_22_gram929 : Tree 12 := .split 1 0x4285 3 6 (53975386756422) box12112_22_gram930 box12112_22_gram935
private theorem box12112_22_gram929_checked : box12112_22_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram917_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram929_run box12112_22_gram929_left_eq box12112_22_gram929_right_eq box12112_22_gram930_checked box12112_22_gram935_checked

def box12112_22_gram917 : Tree 12 := .split 5 0x91639362927176836132 2 8 (-93948630028777) box12112_22_gram918 box12112_22_gram929
private theorem box12112_22_gram917_checked : box12112_22_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram893_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram917_run box12112_22_gram917_left_eq box12112_22_gram917_right_eq box12112_22_gram918_checked box12112_22_gram929_checked

def box12112_22_gram893 : Tree 12 := .split 1 0x7283 3 6 (42124539886282) box12112_22_gram894 box12112_22_gram917
private theorem box12112_22_gram893_checked : box12112_22_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram892_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram893_run box12112_22_gram893_left_eq box12112_22_gram893_right_eq box12112_22_gram894_checked box12112_22_gram917_checked

private def box12112_22_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram892_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132))).map Grid.toRows)
private def box12112_22_gram936_run0 : Option (Grid 12) := box12112_22_gram936_run0Rows.map Grid.ofRows
private theorem box12112_22_gram936_run0_eq : (box12112_22_gram892_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132)) = box12112_22_gram936_run0 := by decide +kernel

private theorem box12112_22_gram936_run : box12112_22_gram892_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132) = box12112_22_gram936_run0 :=
  box12112_22_gram936_run0_eq

def box12112_22_gram936 : Tree 12 := .close 9 0x432043854285842142858163618286528132
private theorem box12112_22_gram936_checked : box12112_22_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram892_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram936_run (by decide +kernel)

def box12112_22_gram892 : Tree 12 := .split 6 0x425151325120506365326032 2 8 (-71131076820884) box12112_22_gram893 box12112_22_gram936
private theorem box12112_22_gram892_checked : box12112_22_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram891_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram892_run box12112_22_gram892_left_eq box12112_22_gram892_right_eq box12112_22_gram893_checked box12112_22_gram936_checked

private def box12112_22_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram891_right.bind (run row12112Orientation.signs 3 0x867376326132))).map Grid.toRows)
private def box12112_22_gram937_run0 : Option (Grid 12) := box12112_22_gram937_run0Rows.map Grid.ofRows
private theorem box12112_22_gram937_run0_eq : (box12112_22_gram891_right.bind (run row12112Orientation.signs 3 0x867376326132)) = box12112_22_gram937_run0 := by decide +kernel

private theorem box12112_22_gram937_run : box12112_22_gram891_right.bind (run row12112Orientation.signs 3 0x867376326132) = box12112_22_gram937_run0 :=
  box12112_22_gram937_run0_eq

private def box12112_22_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram937_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram937_left : Option (Grid 12) := box12112_22_gram937_leftRows.map Grid.ofRows
private theorem box12112_22_gram937_left_eq : splitChild? row12112Orientation.signs box12112_22_gram937_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram937_left := by decide +kernel

private def box12112_22_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram937_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram937_right : Option (Grid 12) := box12112_22_gram937_rightRows.map Grid.ofRows
private theorem box12112_22_gram937_right_eq : splitChild? row12112Orientation.signs box12112_22_gram937_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram937_right := by decide +kernel

private def box12112_22_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram937_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582))).map Grid.toRows)
private def box12112_22_gram938_run0 : Option (Grid 12) := box12112_22_gram938_run0Rows.map Grid.ofRows
private theorem box12112_22_gram938_run0_eq : (box12112_22_gram937_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582)) = box12112_22_gram938_run0 := by decide +kernel

private theorem box12112_22_gram938_run : box12112_22_gram937_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582) = box12112_22_gram938_run0 :=
  box12112_22_gram938_run0_eq

private def box12112_22_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram938_run0 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram938_left : Option (Grid 12) := box12112_22_gram938_leftRows.map Grid.ofRows
private theorem box12112_22_gram938_left_eq : splitChild? row12112Orientation.signs box12112_22_gram938_run0 0 0 3 6 (89527927366841) false = box12112_22_gram938_left := by decide +kernel

private def box12112_22_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram938_run0 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram938_right : Option (Grid 12) := box12112_22_gram938_rightRows.map Grid.ofRows
private theorem box12112_22_gram938_right_eq : splitChild? row12112Orientation.signs box12112_22_gram938_run0 0 0 3 6 (89527927366841) true = box12112_22_gram938_right := by decide +kernel

private def box12112_22_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram938_left.bind (run row12112Orientation.signs 18 0xb387439193629271a19472639162b1329271b860b1607683b2639163b063936261326032))).map Grid.toRows)
private def box12112_22_gram939_run0 : Option (Grid 12) := box12112_22_gram939_run0Rows.map Grid.ofRows
private theorem box12112_22_gram939_run0_eq : (box12112_22_gram938_left.bind (run row12112Orientation.signs 18 0xb387439193629271a19472639162b1329271b860b1607683b2639163b063936261326032)) = box12112_22_gram939_run0 := by decide +kernel

private theorem box12112_22_gram939_run : box12112_22_gram938_left.bind (run row12112Orientation.signs 18 0xb387439193629271a19472639162b1329271b860b1607683b2639163b063936261326032) = box12112_22_gram939_run0 :=
  box12112_22_gram939_run0_eq

private def box12112_22_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram939_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram939_left : Option (Grid 12) := box12112_22_gram939_leftRows.map Grid.ofRows
private theorem box12112_22_gram939_left_eq : splitChild? row12112Orientation.signs box12112_22_gram939_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram939_left := by decide +kernel

private def box12112_22_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram939_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram939_right : Option (Grid 12) := box12112_22_gram939_rightRows.map Grid.ofRows
private theorem box12112_22_gram939_right_eq : splitChild? row12112Orientation.signs box12112_22_gram939_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram939_right := by decide +kernel

private def box12112_22_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram939_left.bind (run row12112Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box12112_22_gram940_run0 : Option (Grid 12) := box12112_22_gram940_run0Rows.map Grid.ofRows
private theorem box12112_22_gram940_run0_eq : (box12112_22_gram939_left.bind (run row12112Orientation.signs 2 0x42104031)) = box12112_22_gram940_run0 := by decide +kernel

private theorem box12112_22_gram940_run : box12112_22_gram939_left.bind (run row12112Orientation.signs 2 0x42104031) = box12112_22_gram940_run0 :=
  box12112_22_gram940_run0_eq

private def box12112_22_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram940_run0 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram940_left : Option (Grid 12) := box12112_22_gram940_leftRows.map Grid.ofRows
private theorem box12112_22_gram940_left_eq : splitChild? row12112Orientation.signs box12112_22_gram940_run0 0 0 3 6 (77677080496701) false = box12112_22_gram940_left := by decide +kernel

private def box12112_22_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram940_run0 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram940_right : Option (Grid 12) := box12112_22_gram940_rightRows.map Grid.ofRows
private theorem box12112_22_gram940_right_eq : splitChild? row12112Orientation.signs box12112_22_gram940_run0 0 0 3 6 (77677080496701) true = box12112_22_gram940_right := by decide +kernel

private def box12112_22_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram940_left.bind (run row12112Orientation.signs 18 0x619464324261432164304230429661944063403143216430423040314321439191626132))).map Grid.toRows)
private def box12112_22_gram941_run0 : Option (Grid 12) := box12112_22_gram941_run0Rows.map Grid.ofRows
private theorem box12112_22_gram941_run0_eq : (box12112_22_gram940_left.bind (run row12112Orientation.signs 18 0x619464324261432164304230429661944063403143216430423040314321439191626132)) = box12112_22_gram941_run0 := by decide +kernel

private theorem box12112_22_gram941_run : box12112_22_gram940_left.bind (run row12112Orientation.signs 18 0x619464324261432164304230429661944063403143216430423040314321439191626132) = box12112_22_gram941_run0 :=
  box12112_22_gram941_run0_eq

def box12112_22_gram941 : Tree 12 := .close 18 0x619464324261432164304230429661944063403143216430423040314321439191626132
private theorem box12112_22_gram941_checked : box12112_22_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram940_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram941_run (by decide +kernel)

private def box12112_22_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram940_right.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a4b342a142b432b261403143214230b387429661944063b17240314321b860643042307285403175214321b2637263b0634391b387a1947683b863916261326032))).map Grid.toRows)
private def box12112_22_gram942_run0 : Option (Grid 12) := box12112_22_gram942_run0Rows.map Grid.ofRows
private theorem box12112_22_gram942_run0_eq : (box12112_22_gram940_right.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a4b342a142b432b261403143214230b387429661944063b17240314321b860643042307285403175214321b2637263b0634391b387a1947683b863916261326032)) = box12112_22_gram942_run0 := by decide +kernel

private def box12112_22_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram942_run0.bind (run row12112Orientation.signs 9 0xb172b142b432b2614261432164304230b1a4))).map Grid.toRows)
private def box12112_22_gram942_run32 : Option (Grid 12) := box12112_22_gram942_run32Rows.map Grid.ofRows
private theorem box12112_22_gram942_run32_eq : (box12112_22_gram942_run0.bind (run row12112Orientation.signs 9 0xb172b142b432b2614261432164304230b1a4)) = box12112_22_gram942_run32 := by decide +kernel

private theorem box12112_22_gram942_run : box12112_22_gram940_right.bind (run row12112Orientation.signs 41 0xb172b142b432b2614261432164304230b1a4b342a142b432b261403143214230b387429661944063b17240314321b860643042307285403175214321b2637263b0634391b387a1947683b863916261326032) = box12112_22_gram942_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb172b142b432b2614261432164304230b1a4b342a142b432b261403143214230b387429661944063b17240314321b860643042307285403175214321b2637263b0634391b387a1947683b863916261326032 box12112_22_gram942_run0_eq (box12112_22_gram942_run32_eq)

def box12112_22_gram942 : Tree 12 := .close 41 0xb172b142b432b2614261432164304230b1a4b342a142b432b261403143214230b387429661944063b17240314321b860643042307285403175214321b2637263b0634391b387a1947683b863916261326032
private theorem box12112_22_gram942_checked : box12112_22_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram940_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram942_run (by decide +kernel)

def box12112_22_gram940 : Tree 12 := .split 2 0x42104031 3 6 (77677080496701) box12112_22_gram941 box12112_22_gram942
private theorem box12112_22_gram940_checked : box12112_22_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram939_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram940_run box12112_22_gram940_left_eq box12112_22_gram940_right_eq box12112_22_gram941_checked box12112_22_gram942_checked

private def box12112_22_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram939_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b2614261432164304230b387b1a4a19461949164b873a982b172b342a142b4329261a241403143216430423042966194b263406340314321643042304210b38740314321b8604285b063))).map Grid.toRows)
private def box12112_22_gram943_run0 : Option (Grid 12) := box12112_22_gram943_run0Rows.map Grid.ofRows
private theorem box12112_22_gram943_run0_eq : (box12112_22_gram939_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b2614261432164304230b387b1a4a19461949164b873a982b172b342a142b4329261a241403143216430423042966194b263406340314321643042304210b38740314321b8604285b063)) = box12112_22_gram943_run0 := by decide +kernel

private def box12112_22_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram943_run0.bind (run row12112Orientation.signs 8 0x71b2b142b432b2614261432164304230))).map Grid.toRows)
private def box12112_22_gram943_run32 : Option (Grid 12) := box12112_22_gram943_run32Rows.map Grid.ofRows
private theorem box12112_22_gram943_run32_eq : (box12112_22_gram943_run0.bind (run row12112Orientation.signs 8 0x71b2b142b432b2614261432164304230)) = box12112_22_gram943_run32 := by decide +kernel

private theorem box12112_22_gram943_run : box12112_22_gram939_right.bind (run row12112Orientation.signs 40 0x71b2b142b432b2614261432164304230b387b1a4a19461949164b873a982b172b342a142b4329261a241403143216430423042966194b263406340314321643042304210b38740314321b8604285b063) = box12112_22_gram943_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x71b2b142b432b2614261432164304230b387b1a4a19461949164b873a982b172b342a142b4329261a241403143216430423042966194b263406340314321643042304210b38740314321b8604285b063 box12112_22_gram943_run0_eq (box12112_22_gram943_run32_eq)

def box12112_22_gram943 : Tree 12 := .close 40 0x71b2b142b432b2614261432164304230b387b1a4a19461949164b873a982b172b342a142b4329261a241403143216430423042966194b263406340314321643042304210b38740314321b8604285b063
private theorem box12112_22_gram943_checked : box12112_22_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram939_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram943_run (by decide +kernel)

def box12112_22_gram939 : Tree 12 := .split 18 0xb387439193629271a19472639162b1329271b860b1607683b2639163b063936261326032 2 8 (-93948630028777) box12112_22_gram940 box12112_22_gram943
private theorem box12112_22_gram939_checked : box12112_22_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram938_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram939_run box12112_22_gram939_left_eq box12112_22_gram939_right_eq box12112_22_gram940_checked box12112_22_gram943_checked

private def box12112_22_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram938_right.bind (run row12112Orientation.signs 32 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b86343914031b387b8639362439192717263936291629271b120b387a1947683b8637263b063916261326032))).map Grid.toRows)
private def box12112_22_gram944_run0 : Option (Grid 12) := box12112_22_gram944_run0Rows.map Grid.ofRows
private theorem box12112_22_gram944_run0_eq : (box12112_22_gram938_right.bind (run row12112Orientation.signs 32 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b86343914031b387b8639362439192717263936291629271b120b387a1947683b8637263b063916261326032)) = box12112_22_gram944_run0 := by decide +kernel

private def box12112_22_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram944_run0.bind (run row12112Orientation.signs 32 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b263))).map Grid.toRows)
private def box12112_22_gram944_run32 : Option (Grid 12) := box12112_22_gram944_run32Rows.map Grid.ofRows
private theorem box12112_22_gram944_run32_eq : (box12112_22_gram944_run0.bind (run row12112Orientation.signs 32 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b263)) = box12112_22_gram944_run32 := by decide +kernel

private def box12112_22_gram944_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram944_run32.bind (run row12112Orientation.signs 2 0x21b7b263))).map Grid.toRows)
private def box12112_22_gram944_run64 : Option (Grid 12) := box12112_22_gram944_run64Rows.map Grid.ofRows
private theorem box12112_22_gram944_run64_eq : (box12112_22_gram944_run32.bind (run row12112Orientation.signs 2 0x21b7b263)) = box12112_22_gram944_run64 := by decide +kernel

private theorem box12112_22_gram944_run : box12112_22_gram938_right.bind (run row12112Orientation.signs 66 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b86343914031b387b8639362439192717263936291629271b120b387a1947683b8637263b063916261326032) = box12112_22_gram944_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b86343914031b387b8639362439192717263936291629271b120b387a1947683b8637263b063916261326032 box12112_22_gram944_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b263 box12112_22_gram944_run32_eq (box12112_22_gram944_run64_eq))

def box12112_22_gram944 : Tree 12 := .close 66 0x21b7b263b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b43264324031432142304296b2634031432164304230b387b863403143214210b387b86343914031b387b8639362439192717263936291629271b120b387a1947683b8637263b063916261326032
private theorem box12112_22_gram944_checked : box12112_22_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram938_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram944_run (by decide +kernel)

def box12112_22_gram938 : Tree 12 := .split 7 0x4251513251626532927172836582 3 6 (89527927366841) box12112_22_gram939 box12112_22_gram944
private theorem box12112_22_gram938_checked : box12112_22_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram937_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram938_run box12112_22_gram938_left_eq box12112_22_gram938_right_eq box12112_22_gram939_checked box12112_22_gram944_checked

private def box12112_22_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram937_right.bind (run row12112Orientation.signs 4 0x8163618286328132))).map Grid.toRows)
private def box12112_22_gram945_run0 : Option (Grid 12) := box12112_22_gram945_run0Rows.map Grid.ofRows
private theorem box12112_22_gram945_run0_eq : (box12112_22_gram937_right.bind (run row12112Orientation.signs 4 0x8163618286328132)) = box12112_22_gram945_run0 := by decide +kernel

private theorem box12112_22_gram945_run : box12112_22_gram937_right.bind (run row12112Orientation.signs 4 0x8163618286328132) = box12112_22_gram945_run0 :=
  box12112_22_gram945_run0_eq

def box12112_22_gram945 : Tree 12 := .close 4 0x8163618286328132
private theorem box12112_22_gram945_checked : box12112_22_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram937_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram945_run (by decide +kernel)

def box12112_22_gram937 : Tree 12 := .split 3 0x867376326132 2 8 (-71131076820884) box12112_22_gram938 box12112_22_gram945
private theorem box12112_22_gram937_checked : box12112_22_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram891_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram937_run box12112_22_gram937_left_eq box12112_22_gram937_right_eq box12112_22_gram938_checked box12112_22_gram945_checked

def box12112_22_gram891 : Tree 12 := .split 15 0x321072832130421032102130321021303210613021303210603272302130 3 6 (65826233626562) box12112_22_gram892 box12112_22_gram937
theorem box12112_22_gram891_checked : box12112_22_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram799_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram891_run box12112_22_gram891_left_eq box12112_22_gram891_right_eq box12112_22_gram892_checked box12112_22_gram937_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
