module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram930_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_26_gram931_run0 : Option (Grid 12) := box12112_26_gram931_run0Rows.map Grid.ofRows
private theorem box12112_26_gram931_run0_eq : (box12112_26_gram930_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_26_gram931_run0 := by decide +kernel

private theorem box12112_26_gram931_run : box12112_26_gram930_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_26_gram931_run0 :=
  box12112_26_gram931_run0_eq

private def box12112_26_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram931_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram931_left : Option (Grid 12) := box12112_26_gram931_leftRows.map Grid.ofRows
private theorem box12112_26_gram931_left_eq : splitChild? row12112Orientation.signs box12112_26_gram931_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram931_left := by decide +kernel

private def box12112_26_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram931_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram931_right : Option (Grid 12) := box12112_26_gram931_rightRows.map Grid.ofRows
private theorem box12112_26_gram931_right_eq : splitChild? row12112Orientation.signs box12112_26_gram931_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram931_right := by decide +kernel

private theorem box12112_26_gram932_run : box12112_26_gram931_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram931_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram931_left

private def box12112_26_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram931_left 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram932_left : Option (Grid 12) := box12112_26_gram932_leftRows.map Grid.ofRows
private theorem box12112_26_gram932_left_eq : splitChild? row12112Orientation.signs box12112_26_gram931_left 0 0 2 3 (75447991247673) false = box12112_26_gram932_left := by decide +kernel

private def box12112_26_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram931_left 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram932_right : Option (Grid 12) := box12112_26_gram932_rightRows.map Grid.ofRows
private theorem box12112_26_gram932_right_eq : splitChild? row12112Orientation.signs box12112_26_gram931_left 0 0 2 3 (75447991247673) true = box12112_26_gram932_right := by decide +kernel

private def box12112_26_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram932_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130))).map Grid.toRows)
private def box12112_26_gram933_run0 : Option (Grid 12) := box12112_26_gram933_run0Rows.map Grid.ofRows
private theorem box12112_26_gram933_run0_eq : (box12112_26_gram932_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130)) = box12112_26_gram933_run0 := by decide +kernel

private theorem box12112_26_gram933_run : box12112_26_gram932_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130) = box12112_26_gram933_run0 :=
  box12112_26_gram933_run0_eq

private def box12112_26_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram933_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram933_left : Option (Grid 12) := box12112_26_gram933_leftRows.map Grid.ofRows
private theorem box12112_26_gram933_left_eq : splitChild? row12112Orientation.signs box12112_26_gram933_run0 0 0 3 6 (31898843939491) false = box12112_26_gram933_left := by decide +kernel

private def box12112_26_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram933_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram933_right : Option (Grid 12) := box12112_26_gram933_rightRows.map Grid.ofRows
private theorem box12112_26_gram933_right_eq : splitChild? row12112Orientation.signs box12112_26_gram933_run0 0 0 3 6 (31898843939491) true = box12112_26_gram933_right := by decide +kernel

private def box12112_26_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram933_left.bind (run row12112Orientation.signs 4 0x7263768381636132))).map Grid.toRows)
private def box12112_26_gram934_run0 : Option (Grid 12) := box12112_26_gram934_run0Rows.map Grid.ofRows
private theorem box12112_26_gram934_run0_eq : (box12112_26_gram933_left.bind (run row12112Orientation.signs 4 0x7263768381636132)) = box12112_26_gram934_run0 := by decide +kernel

private theorem box12112_26_gram934_run : box12112_26_gram933_left.bind (run row12112Orientation.signs 4 0x7263768381636132) = box12112_26_gram934_run0 :=
  box12112_26_gram934_run0_eq

private def box12112_26_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram934_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram934_left : Option (Grid 12) := box12112_26_gram934_leftRows.map Grid.ofRows
private theorem box12112_26_gram934_left_eq : splitChild? row12112Orientation.signs box12112_26_gram934_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram934_left := by decide +kernel

private def box12112_26_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram934_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram934_right : Option (Grid 12) := box12112_26_gram934_rightRows.map Grid.ofRows
private theorem box12112_26_gram934_right_eq : splitChild? row12112Orientation.signs box12112_26_gram934_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram934_right := by decide +kernel

private def box12112_26_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram934_left.bind (run row12112Orientation.signs 12 0xb263b372b276768372837263816386327683865265325382))).map Grid.toRows)
private def box12112_26_gram935_run0 : Option (Grid 12) := box12112_26_gram935_run0Rows.map Grid.ofRows
private theorem box12112_26_gram935_run0_eq : (box12112_26_gram934_left.bind (run row12112Orientation.signs 12 0xb263b372b276768372837263816386327683865265325382)) = box12112_26_gram935_run0 := by decide +kernel

private theorem box12112_26_gram935_run : box12112_26_gram934_left.bind (run row12112Orientation.signs 12 0xb263b372b276768372837263816386327683865265325382) = box12112_26_gram935_run0 :=
  box12112_26_gram935_run0_eq

private def box12112_26_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram935_run0 0 0 2 3 (67487041390115) false).map Grid.toRows)
private def box12112_26_gram935_left : Option (Grid 12) := box12112_26_gram935_leftRows.map Grid.ofRows
private theorem box12112_26_gram935_left_eq : splitChild? row12112Orientation.signs box12112_26_gram935_run0 0 0 2 3 (67487041390115) false = box12112_26_gram935_left := by decide +kernel

private def box12112_26_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram935_run0 0 0 2 3 (67487041390115) true).map Grid.toRows)
private def box12112_26_gram935_right : Option (Grid 12) := box12112_26_gram935_rightRows.map Grid.ofRows
private theorem box12112_26_gram935_right_eq : splitChild? row12112Orientation.signs box12112_26_gram935_run0 0 0 2 3 (67487041390115) true = box12112_26_gram935_right := by decide +kernel

private def box12112_26_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram935_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130))).map Grid.toRows)
private def box12112_26_gram936_run0 : Option (Grid 12) := box12112_26_gram936_run0Rows.map Grid.ofRows
private theorem box12112_26_gram936_run0_eq : (box12112_26_gram935_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130)) = box12112_26_gram936_run0 := by decide +kernel

private theorem box12112_26_gram936_run : box12112_26_gram935_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130) = box12112_26_gram936_run0 :=
  box12112_26_gram936_run0_eq

def box12112_26_gram936 : Tree 12 := .close 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130
private theorem box12112_26_gram936_checked : box12112_26_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram935_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram936_run (by decide +kernel)

private def box12112_26_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram935_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_26_gram937_run0 : Option (Grid 12) := box12112_26_gram937_run0Rows.map Grid.ofRows
private theorem box12112_26_gram937_run0_eq : (box12112_26_gram935_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130)) = box12112_26_gram937_run0 := by decide +kernel

private theorem box12112_26_gram937_run : box12112_26_gram935_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130) = box12112_26_gram937_run0 :=
  box12112_26_gram937_run0_eq

def box12112_26_gram937 : Tree 12 := .close 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130
private theorem box12112_26_gram937_checked : box12112_26_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram935_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram937_run (by decide +kernel)

def box12112_26_gram935 : Tree 12 := .split 12 0xb263b372b276768372837263816386327683865265325382 2 3 (67487041390115) box12112_26_gram936 box12112_26_gram937
private theorem box12112_26_gram935_checked : box12112_26_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram934_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram935_run box12112_26_gram935_left_eq box12112_26_gram935_right_eq box12112_26_gram936_checked box12112_26_gram937_checked

private def box12112_26_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram934_right.bind (run row12112Orientation.signs 32 0x43626432423143214310421043b2408142514031b38754968465b873b863b26343b2b37265324251b263b372549695865386b2764285768372836582518286328132))).map Grid.toRows)
private def box12112_26_gram938_run0 : Option (Grid 12) := box12112_26_gram938_run0Rows.map Grid.ofRows
private theorem box12112_26_gram938_run0_eq : (box12112_26_gram934_right.bind (run row12112Orientation.signs 32 0x43626432423143214310421043b2408142514031b38754968465b873b863b26343b2b37265324251b263b372549695865386b2764285768372836582518286328132)) = box12112_26_gram938_run0 := by decide +kernel

private def box12112_26_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram938_run0.bind (run row12112Orientation.signs 1 0x4362))).map Grid.toRows)
private def box12112_26_gram938_run32 : Option (Grid 12) := box12112_26_gram938_run32Rows.map Grid.ofRows
private theorem box12112_26_gram938_run32_eq : (box12112_26_gram938_run0.bind (run row12112Orientation.signs 1 0x4362)) = box12112_26_gram938_run32 := by decide +kernel

private theorem box12112_26_gram938_run : box12112_26_gram934_right.bind (run row12112Orientation.signs 33 0x43626432423143214310421043b2408142514031b38754968465b873b863b26343b2b37265324251b263b372549695865386b2764285768372836582518286328132) = box12112_26_gram938_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x43626432423143214310421043b2408142514031b38754968465b873b863b26343b2b37265324251b263b372549695865386b2764285768372836582518286328132 box12112_26_gram938_run0_eq (box12112_26_gram938_run32_eq)

def box12112_26_gram938 : Tree 12 := .close 33 0x43626432423143214310421043b2408142514031b38754968465b873b863b26343b2b37265324251b263b372549695865386b2764285768372836582518286328132
private theorem box12112_26_gram938_checked : box12112_26_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram934_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram938_run (by decide +kernel)

def box12112_26_gram934 : Tree 12 := .split 4 0x7263768381636132 2 8 (-106910469005981) box12112_26_gram935 box12112_26_gram938
private theorem box12112_26_gram934_checked : box12112_26_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram933_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram934_run box12112_26_gram934_left_eq box12112_26_gram934_right_eq box12112_26_gram935_checked box12112_26_gram938_checked

private def box12112_26_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram933_right.bind (run row12112Orientation.signs 5 0x76838163865265326132))).map Grid.toRows)
private def box12112_26_gram939_run0 : Option (Grid 12) := box12112_26_gram939_run0Rows.map Grid.ofRows
private theorem box12112_26_gram939_run0_eq : (box12112_26_gram933_right.bind (run row12112Orientation.signs 5 0x76838163865265326132)) = box12112_26_gram939_run0 := by decide +kernel

private theorem box12112_26_gram939_run : box12112_26_gram933_right.bind (run row12112Orientation.signs 5 0x76838163865265326132) = box12112_26_gram939_run0 :=
  box12112_26_gram939_run0_eq

private def box12112_26_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram939_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram939_left : Option (Grid 12) := box12112_26_gram939_leftRows.map Grid.ofRows
private theorem box12112_26_gram939_left_eq : splitChild? row12112Orientation.signs box12112_26_gram939_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram939_left := by decide +kernel

private def box12112_26_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram939_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram939_right : Option (Grid 12) := box12112_26_gram939_rightRows.map Grid.ofRows
private theorem box12112_26_gram939_right_eq : splitChild? row12112Orientation.signs box12112_26_gram939_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram939_right := by decide +kernel

private def box12112_26_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram939_left.bind (run row12112Orientation.signs 15 0xb372b263b372b263b372b263728391639362815251329271728575635382))).map Grid.toRows)
private def box12112_26_gram940_run0 : Option (Grid 12) := box12112_26_gram940_run0Rows.map Grid.ofRows
private theorem box12112_26_gram940_run0_eq : (box12112_26_gram939_left.bind (run row12112Orientation.signs 15 0xb372b263b372b263b372b263728391639362815251329271728575635382)) = box12112_26_gram940_run0 := by decide +kernel

private theorem box12112_26_gram940_run : box12112_26_gram939_left.bind (run row12112Orientation.signs 15 0xb372b263b372b263b372b263728391639362815251329271728575635382) = box12112_26_gram940_run0 :=
  box12112_26_gram940_run0_eq

private def box12112_26_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram940_run0 0 0 2 3 (67487041390115) false).map Grid.toRows)
private def box12112_26_gram940_left : Option (Grid 12) := box12112_26_gram940_leftRows.map Grid.ofRows
private theorem box12112_26_gram940_left_eq : splitChild? row12112Orientation.signs box12112_26_gram940_run0 0 0 2 3 (67487041390115) false = box12112_26_gram940_left := by decide +kernel

private def box12112_26_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram940_run0 0 0 2 3 (67487041390115) true).map Grid.toRows)
private def box12112_26_gram940_right : Option (Grid 12) := box12112_26_gram940_rightRows.map Grid.ofRows
private theorem box12112_26_gram940_right_eq : splitChild? row12112Orientation.signs box12112_26_gram940_run0 0 0 2 3 (67487041390115) true = box12112_26_gram940_right := by decide +kernel

private def box12112_26_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram940_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_26_gram941_run0 : Option (Grid 12) := box12112_26_gram941_run0Rows.map Grid.ofRows
private theorem box12112_26_gram941_run0_eq : (box12112_26_gram940_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130)) = box12112_26_gram941_run0 := by decide +kernel

private theorem box12112_26_gram941_run : box12112_26_gram940_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130) = box12112_26_gram941_run0 :=
  box12112_26_gram941_run0_eq

def box12112_26_gram941 : Tree 12 := .close 13 0xb1a5a194b5635382518291626532b13281326132513292712130
private theorem box12112_26_gram941_checked : box12112_26_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram940_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram941_run (by decide +kernel)

private def box12112_26_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram940_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b26351829362653281327132513292712130))).map Grid.toRows)
private def box12112_26_gram942_run0 : Option (Grid 12) := box12112_26_gram942_run0Rows.map Grid.ofRows
private theorem box12112_26_gram942_run0_eq : (box12112_26_gram940_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b26351829362653281327132513292712130)) = box12112_26_gram942_run0 := by decide +kernel

private theorem box12112_26_gram942_run : box12112_26_gram940_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b26351829362653281327132513292712130) = box12112_26_gram942_run0 :=
  box12112_26_gram942_run0_eq

def box12112_26_gram942 : Tree 12 := .close 15 0x21b7b1a5a19472839183b563b26351829362653281327132513292712130
private theorem box12112_26_gram942_checked : box12112_26_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram940_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram942_run (by decide +kernel)

def box12112_26_gram940 : Tree 12 := .split 15 0xb372b263b372b263b372b263728391639362815251329271728575635382 2 3 (67487041390115) box12112_26_gram941 box12112_26_gram942
private theorem box12112_26_gram940_checked : box12112_26_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram939_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram940_run box12112_26_gram940_left_eq box12112_26_gram940_right_eq box12112_26_gram941_checked box12112_26_gram942_checked

private def box12112_26_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram939_right.bind (run row12112Orientation.signs 9 0x619491846481846184656582918286328132))).map Grid.toRows)
private def box12112_26_gram943_run0 : Option (Grid 12) := box12112_26_gram943_run0Rows.map Grid.ofRows
private theorem box12112_26_gram943_run0_eq : (box12112_26_gram939_right.bind (run row12112Orientation.signs 9 0x619491846481846184656582918286328132)) = box12112_26_gram943_run0 := by decide +kernel

private theorem box12112_26_gram943_run : box12112_26_gram939_right.bind (run row12112Orientation.signs 9 0x619491846481846184656582918286328132) = box12112_26_gram943_run0 :=
  box12112_26_gram943_run0_eq

def box12112_26_gram943 : Tree 12 := .close 9 0x619491846481846184656582918286328132
private theorem box12112_26_gram943_checked : box12112_26_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram939_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram943_run (by decide +kernel)

def box12112_26_gram939 : Tree 12 := .split 5 0x76838163865265326132 2 8 (-106910469005981) box12112_26_gram940 box12112_26_gram943
private theorem box12112_26_gram939_checked : box12112_26_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram933_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram939_run box12112_26_gram939_left_eq box12112_26_gram939_right_eq box12112_26_gram940_checked box12112_26_gram943_checked

def box12112_26_gram933 : Tree 12 := .split 7 0xb162865281526532613251322130 3 6 (31898843939491) box12112_26_gram934 box12112_26_gram939
private theorem box12112_26_gram933_checked : box12112_26_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram932_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram933_run box12112_26_gram933_left_eq box12112_26_gram933_right_eq box12112_26_gram934_checked box12112_26_gram939_checked

private def box12112_26_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram932_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130))).map Grid.toRows)
private def box12112_26_gram944_run0 : Option (Grid 12) := box12112_26_gram944_run0Rows.map Grid.ofRows
private theorem box12112_26_gram944_run0_eq : (box12112_26_gram932_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130)) = box12112_26_gram944_run0 := by decide +kernel

private theorem box12112_26_gram944_run : box12112_26_gram932_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130) = box12112_26_gram944_run0 :=
  box12112_26_gram944_run0_eq

private def box12112_26_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram944_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram944_left : Option (Grid 12) := box12112_26_gram944_leftRows.map Grid.ofRows
private theorem box12112_26_gram944_left_eq : splitChild? row12112Orientation.signs box12112_26_gram944_run0 0 0 3 6 (31898843939491) false = box12112_26_gram944_left := by decide +kernel

private def box12112_26_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram944_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram944_right : Option (Grid 12) := box12112_26_gram944_rightRows.map Grid.ofRows
private theorem box12112_26_gram944_right_eq : splitChild? row12112Orientation.signs box12112_26_gram944_run0 0 0 3 6 (31898843939491) true = box12112_26_gram944_right := by decide +kernel

private def box12112_26_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram944_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_26_gram945_run0 : Option (Grid 12) := box12112_26_gram945_run0Rows.map Grid.ofRows
private theorem box12112_26_gram945_run0_eq : (box12112_26_gram944_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_26_gram945_run0 := by decide +kernel

private theorem box12112_26_gram945_run : box12112_26_gram944_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_26_gram945_run0 :=
  box12112_26_gram945_run0_eq

private def box12112_26_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram945_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram945_left : Option (Grid 12) := box12112_26_gram945_leftRows.map Grid.ofRows
private theorem box12112_26_gram945_left_eq : splitChild? row12112Orientation.signs box12112_26_gram945_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram945_left := by decide +kernel

private def box12112_26_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram945_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram945_right : Option (Grid 12) := box12112_26_gram945_rightRows.map Grid.ofRows
private theorem box12112_26_gram945_right_eq : splitChild? row12112Orientation.signs box12112_26_gram945_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram945_right := by decide +kernel

private def box12112_26_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram945_left.bind (run row12112Orientation.signs 6 0x907170637683728391838132))).map Grid.toRows)
private def box12112_26_gram946_run0 : Option (Grid 12) := box12112_26_gram946_run0Rows.map Grid.ofRows
private theorem box12112_26_gram946_run0_eq : (box12112_26_gram945_left.bind (run row12112Orientation.signs 6 0x907170637683728391838132)) = box12112_26_gram946_run0 := by decide +kernel

private theorem box12112_26_gram946_run : box12112_26_gram945_left.bind (run row12112Orientation.signs 6 0x907170637683728391838132) = box12112_26_gram946_run0 :=
  box12112_26_gram946_run0_eq

private def box12112_26_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram946_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram946_left : Option (Grid 12) := box12112_26_gram946_leftRows.map Grid.ofRows
private theorem box12112_26_gram946_left_eq : splitChild? row12112Orientation.signs box12112_26_gram946_run0 0 0 2 3 (83408941105231) false = box12112_26_gram946_left := by decide +kernel

private def box12112_26_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram946_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram946_right : Option (Grid 12) := box12112_26_gram946_rightRows.map Grid.ofRows
private theorem box12112_26_gram946_right_eq : splitChild? row12112Orientation.signs box12112_26_gram946_run0 0 0 2 3 (83408941105231) true = box12112_26_gram946_right := by decide +kernel

private def box12112_26_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram946_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130))).map Grid.toRows)
private def box12112_26_gram947_run0 : Option (Grid 12) := box12112_26_gram947_run0Rows.map Grid.ofRows
private theorem box12112_26_gram947_run0_eq : (box12112_26_gram946_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130)) = box12112_26_gram947_run0 := by decide +kernel

private theorem box12112_26_gram947_run : box12112_26_gram946_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130) = box12112_26_gram947_run0 :=
  box12112_26_gram947_run0_eq

def box12112_26_gram947 : Tree 12 := .close 18 0x619464304031432142104391936292717285728391839362815281326132513292712130
private theorem box12112_26_gram947_checked : box12112_26_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram946_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram947_run (by decide +kernel)

private def box12112_26_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram946_right.bind (run row12112Orientation.signs 25 0x9164649164309183816393624031432186909286439190718690421091837063938290628632763281326132603292712130))).map Grid.toRows)
private def box12112_26_gram948_run0 : Option (Grid 12) := box12112_26_gram948_run0Rows.map Grid.ofRows
private theorem box12112_26_gram948_run0_eq : (box12112_26_gram946_right.bind (run row12112Orientation.signs 25 0x9164649164309183816393624031432186909286439190718690421091837063938290628632763281326132603292712130)) = box12112_26_gram948_run0 := by decide +kernel

private theorem box12112_26_gram948_run : box12112_26_gram946_right.bind (run row12112Orientation.signs 25 0x9164649164309183816393624031432186909286439190718690421091837063938290628632763281326132603292712130) = box12112_26_gram948_run0 :=
  box12112_26_gram948_run0_eq

def box12112_26_gram948 : Tree 12 := .close 25 0x9164649164309183816393624031432186909286439190718690421091837063938290628632763281326132603292712130
private theorem box12112_26_gram948_checked : box12112_26_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram946_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram948_run (by decide +kernel)

def box12112_26_gram946 : Tree 12 := .split 6 0x907170637683728391838132 2 3 (83408941105231) box12112_26_gram947 box12112_26_gram948
private theorem box12112_26_gram946_checked : box12112_26_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram945_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram946_run box12112_26_gram946_left_eq box12112_26_gram946_right_eq box12112_26_gram947_checked box12112_26_gram948_checked

private def box12112_26_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram945_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_26_gram949_run0 : Option (Grid 12) := box12112_26_gram949_run0Rows.map Grid.ofRows
private theorem box12112_26_gram949_run0_eq : (box12112_26_gram945_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_26_gram949_run0 := by decide +kernel

private theorem box12112_26_gram949_run : box12112_26_gram945_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_26_gram949_run0 :=
  box12112_26_gram949_run0_eq

private def box12112_26_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram949_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram949_left : Option (Grid 12) := box12112_26_gram949_leftRows.map Grid.ofRows
private theorem box12112_26_gram949_left_eq : splitChild? row12112Orientation.signs box12112_26_gram949_run0 0 0 2 3 (83408941105231) false = box12112_26_gram949_left := by decide +kernel

private def box12112_26_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram949_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram949_right : Option (Grid 12) := box12112_26_gram949_rightRows.map Grid.ofRows
private theorem box12112_26_gram949_right_eq : splitChild? row12112Orientation.signs box12112_26_gram949_run0 0 0 2 3 (83408941105231) true = box12112_26_gram949_right := by decide +kernel

private def box12112_26_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram949_left.bind (run row12112Orientation.signs 24 0x21b7b1a5b563b263b372b2635182b3726532813271328130a19472839183b263b1635382936281326132803292712130))).map Grid.toRows)
private def box12112_26_gram950_run0 : Option (Grid 12) := box12112_26_gram950_run0Rows.map Grid.ofRows
private theorem box12112_26_gram950_run0_eq : (box12112_26_gram949_left.bind (run row12112Orientation.signs 24 0x21b7b1a5b563b263b372b2635182b3726532813271328130a19472839183b263b1635382936281326132803292712130)) = box12112_26_gram950_run0 := by decide +kernel

private theorem box12112_26_gram950_run : box12112_26_gram949_left.bind (run row12112Orientation.signs 24 0x21b7b1a5b563b263b372b2635182b3726532813271328130a19472839183b263b1635382936281326132803292712130) = box12112_26_gram950_run0 :=
  box12112_26_gram950_run0_eq

def box12112_26_gram950 : Tree 12 := .close 24 0x21b7b1a5b563b263b372b2635182b3726532813271328130a19472839183b263b1635382936281326132803292712130
private theorem box12112_26_gram950_checked : box12112_26_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram949_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram950_run (by decide +kernel)

private def box12112_26_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram949_right.bind (run row12112Orientation.signs 12 0x869090717063763292717283918390628132513260322130))).map Grid.toRows)
private def box12112_26_gram951_run0 : Option (Grid 12) := box12112_26_gram951_run0Rows.map Grid.ofRows
private theorem box12112_26_gram951_run0_eq : (box12112_26_gram949_right.bind (run row12112Orientation.signs 12 0x869090717063763292717283918390628132513260322130)) = box12112_26_gram951_run0 := by decide +kernel

private theorem box12112_26_gram951_run : box12112_26_gram949_right.bind (run row12112Orientation.signs 12 0x869090717063763292717283918390628132513260322130) = box12112_26_gram951_run0 :=
  box12112_26_gram951_run0_eq

private def box12112_26_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram951_run0 0 0 3 6 (26002963141404) false).map Grid.toRows)
private def box12112_26_gram951_left : Option (Grid 12) := box12112_26_gram951_leftRows.map Grid.ofRows
private theorem box12112_26_gram951_left_eq : splitChild? row12112Orientation.signs box12112_26_gram951_run0 0 0 3 6 (26002963141404) false = box12112_26_gram951_left := by decide +kernel

private def box12112_26_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram951_run0 0 0 3 6 (26002963141404) true).map Grid.toRows)
private def box12112_26_gram951_right : Option (Grid 12) := box12112_26_gram951_rightRows.map Grid.ofRows
private theorem box12112_26_gram951_right_eq : splitChild? row12112Orientation.signs box12112_26_gram951_run0 0 0 3 6 (26002963141404) true = box12112_26_gram951_right := by decide +kernel

private def box12112_26_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram951_left.bind (run row12112Orientation.signs 32 0xb0414031b421432142304210b1a5b563b263b0634063b372b172b4324031432142104285a194b263a982b37243915461a2517283b26372635182936281329271b376a194768391837183b1638163658293628632653261326032))).map Grid.toRows)
private def box12112_26_gram952_run0 : Option (Grid 12) := box12112_26_gram952_run0Rows.map Grid.ofRows
private theorem box12112_26_gram952_run0_eq : (box12112_26_gram951_left.bind (run row12112Orientation.signs 32 0xb0414031b421432142304210b1a5b563b263b0634063b372b172b4324031432142104285a194b263a982b37243915461a2517283b26372635182936281329271b376a194768391837183b1638163658293628632653261326032)) = box12112_26_gram952_run0 := by decide +kernel

private def box12112_26_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram952_run0.bind (run row12112Orientation.signs 13 0xb0414031b421432142304210b1a5b563b263b0634063b372b172))).map Grid.toRows)
private def box12112_26_gram952_run32 : Option (Grid 12) := box12112_26_gram952_run32Rows.map Grid.ofRows
private theorem box12112_26_gram952_run32_eq : (box12112_26_gram952_run0.bind (run row12112Orientation.signs 13 0xb0414031b421432142304210b1a5b563b263b0634063b372b172)) = box12112_26_gram952_run32 := by decide +kernel

private theorem box12112_26_gram952_run : box12112_26_gram951_left.bind (run row12112Orientation.signs 45 0xb0414031b421432142304210b1a5b563b263b0634063b372b172b4324031432142104285a194b263a982b37243915461a2517283b26372635182936281329271b376a194768391837183b1638163658293628632653261326032) = box12112_26_gram952_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb0414031b421432142304210b1a5b563b263b0634063b372b172b4324031432142104285a194b263a982b37243915461a2517283b26372635182936281329271b376a194768391837183b1638163658293628632653261326032 box12112_26_gram952_run0_eq (box12112_26_gram952_run32_eq)

def box12112_26_gram952 : Tree 12 := .close 45 0xb0414031b421432142304210b1a5b563b263b0634063b372b172b4324031432142104285a194b263a982b37243915461a2517283b26372635182936281329271b376a194768391837183b1638163658293628632653261326032
private theorem box12112_26_gram952_checked : box12112_26_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram951_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram952_run (by decide +kernel)

private def box12112_26_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram951_right.bind (run row12112Orientation.signs 32 0xb16464b3b463b372b172b43264818431432164804210b1a54285a194b563b263b37284915461403153217283b2637263518281324391b160b37676839183816380636582936286328690906261326032))).map Grid.toRows)
private def box12112_26_gram953_run0 : Option (Grid 12) := box12112_26_gram953_run0Rows.map Grid.ofRows
private theorem box12112_26_gram953_run0_eq : (box12112_26_gram951_right.bind (run row12112Orientation.signs 32 0xb16464b3b463b372b172b43264818431432164804210b1a54285a194b563b263b37284915461403153217283b2637263518281324391b160b37676839183816380636582936286328690906261326032)) = box12112_26_gram953_run0 := by decide +kernel

private def box12112_26_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram953_run0.bind (run row12112Orientation.signs 8 0xb16464b3b463b372b172b43264818431))).map Grid.toRows)
private def box12112_26_gram953_run32 : Option (Grid 12) := box12112_26_gram953_run32Rows.map Grid.ofRows
private theorem box12112_26_gram953_run32_eq : (box12112_26_gram953_run0.bind (run row12112Orientation.signs 8 0xb16464b3b463b372b172b43264818431)) = box12112_26_gram953_run32 := by decide +kernel

private theorem box12112_26_gram953_run : box12112_26_gram951_right.bind (run row12112Orientation.signs 40 0xb16464b3b463b372b172b43264818431432164804210b1a54285a194b563b263b37284915461403153217283b2637263518281324391b160b37676839183816380636582936286328690906261326032) = box12112_26_gram953_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb16464b3b463b372b172b43264818431432164804210b1a54285a194b563b263b37284915461403153217283b2637263518281324391b160b37676839183816380636582936286328690906261326032 box12112_26_gram953_run0_eq (box12112_26_gram953_run32_eq)

def box12112_26_gram953 : Tree 12 := .close 40 0xb16464b3b463b372b172b43264818431432164804210b1a54285a194b563b263b37284915461403153217283b2637263518281324391b160b37676839183816380636582936286328690906261326032
private theorem box12112_26_gram953_checked : box12112_26_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram951_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram953_run (by decide +kernel)

def box12112_26_gram951 : Tree 12 := .split 12 0x869090717063763292717283918390628132513260322130 3 6 (26002963141404) box12112_26_gram952 box12112_26_gram953
private theorem box12112_26_gram951_checked : box12112_26_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram949_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram951_run box12112_26_gram951_left_eq box12112_26_gram951_right_eq box12112_26_gram952_checked box12112_26_gram953_checked

def box12112_26_gram949 : Tree 12 := .split 1 0x7285 2 3 (83408941105231) box12112_26_gram950 box12112_26_gram951
private theorem box12112_26_gram949_checked : box12112_26_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram945_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram949_run box12112_26_gram949_left_eq box12112_26_gram949_right_eq box12112_26_gram950_checked box12112_26_gram951_checked

def box12112_26_gram945 : Tree 12 := .split 4 0x8673936290626032 2 8 (-106910469005981) box12112_26_gram946 box12112_26_gram949
private theorem box12112_26_gram945_checked : box12112_26_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram944_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram945_run box12112_26_gram945_left_eq box12112_26_gram945_right_eq box12112_26_gram946_checked box12112_26_gram949_checked

private def box12112_26_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram944_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_26_gram954_run0 : Option (Grid 12) := box12112_26_gram954_run0Rows.map Grid.ofRows
private theorem box12112_26_gram954_run0_eq : (box12112_26_gram944_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_26_gram954_run0 := by decide +kernel

private theorem box12112_26_gram954_run : box12112_26_gram944_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_26_gram954_run0 :=
  box12112_26_gram954_run0_eq

private def box12112_26_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram954_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram954_left : Option (Grid 12) := box12112_26_gram954_leftRows.map Grid.ofRows
private theorem box12112_26_gram954_left_eq : splitChild? row12112Orientation.signs box12112_26_gram954_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram954_left := by decide +kernel

private def box12112_26_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram954_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram954_right : Option (Grid 12) := box12112_26_gram954_rightRows.map Grid.ofRows
private theorem box12112_26_gram954_right_eq : splitChild? row12112Orientation.signs box12112_26_gram954_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram954_right := by decide +kernel

private def box12112_26_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram954_left.bind (run row12112Orientation.signs 3 0x728391838132))).map Grid.toRows)
private def box12112_26_gram955_run0 : Option (Grid 12) := box12112_26_gram955_run0Rows.map Grid.ofRows
private theorem box12112_26_gram955_run0_eq : (box12112_26_gram954_left.bind (run row12112Orientation.signs 3 0x728391838132)) = box12112_26_gram955_run0 := by decide +kernel

private theorem box12112_26_gram955_run : box12112_26_gram954_left.bind (run row12112Orientation.signs 3 0x728391838132) = box12112_26_gram955_run0 :=
  box12112_26_gram955_run0_eq

private def box12112_26_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram955_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram955_left : Option (Grid 12) := box12112_26_gram955_leftRows.map Grid.ofRows
private theorem box12112_26_gram955_left_eq : splitChild? row12112Orientation.signs box12112_26_gram955_run0 0 0 2 3 (83408941105231) false = box12112_26_gram955_left := by decide +kernel

private def box12112_26_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram955_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram955_right : Option (Grid 12) := box12112_26_gram955_rightRows.map Grid.ofRows
private theorem box12112_26_gram955_right_eq : splitChild? row12112Orientation.signs box12112_26_gram955_run0 0 0 2 3 (83408941105231) true = box12112_26_gram955_right := by decide +kernel

private def box12112_26_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram955_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_26_gram956_run0 : Option (Grid 12) := box12112_26_gram956_run0Rows.map Grid.ofRows
private theorem box12112_26_gram956_run0_eq : (box12112_26_gram955_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130)) = box12112_26_gram956_run0 := by decide +kernel

private theorem box12112_26_gram956_run : box12112_26_gram955_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130) = box12112_26_gram956_run0 :=
  box12112_26_gram956_run0_eq

def box12112_26_gram956 : Tree 12 := .close 15 0x619464304031432143914210918393628152813261325132603292712130
private theorem box12112_26_gram956_checked : box12112_26_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram956_run (by decide +kernel)

private def box12112_26_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram955_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281326132513260329271))).map Grid.toRows)
private def box12112_26_gram957_run0 : Option (Grid 12) := box12112_26_gram957_run0Rows.map Grid.ofRows
private theorem box12112_26_gram957_run0_eq : (box12112_26_gram955_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281326132513260329271)) = box12112_26_gram957_run0 := by decide +kernel

private theorem box12112_26_gram957_run : box12112_26_gram955_right.bind (run row12112Orientation.signs 14 0x61946430403143214391425142109183936281326132513260329271) = box12112_26_gram957_run0 :=
  box12112_26_gram957_run0_eq

def box12112_26_gram957 : Tree 12 := .close 14 0x61946430403143214391425142109183936281326132513260329271
private theorem box12112_26_gram957_checked : box12112_26_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram955_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram957_run (by decide +kernel)

def box12112_26_gram955 : Tree 12 := .split 3 0x728391838132 2 3 (83408941105231) box12112_26_gram956 box12112_26_gram957
private theorem box12112_26_gram955_checked : box12112_26_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram954_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram955_run box12112_26_gram955_left_eq box12112_26_gram955_right_eq box12112_26_gram956_checked box12112_26_gram957_checked

private theorem box12112_26_gram958_run : box12112_26_gram954_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram954_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram954_right

private def box12112_26_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram954_right 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram958_left : Option (Grid 12) := box12112_26_gram958_leftRows.map Grid.ofRows
private theorem box12112_26_gram958_left_eq : splitChild? row12112Orientation.signs box12112_26_gram954_right 0 0 2 3 (83408941105231) false = box12112_26_gram958_left := by decide +kernel

private def box12112_26_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram954_right 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram958_right : Option (Grid 12) := box12112_26_gram958_rightRows.map Grid.ofRows
private theorem box12112_26_gram958_right_eq : splitChild? row12112Orientation.signs box12112_26_gram954_right 0 0 2 3 (83408941105231) true = box12112_26_gram958_right := by decide +kernel

private def box12112_26_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram958_left.bind (run row12112Orientation.signs 18 0x865464818461546164515496958651828632653281325382865281526532613251322130))).map Grid.toRows)
private def box12112_26_gram959_run0 : Option (Grid 12) := box12112_26_gram959_run0Rows.map Grid.ofRows
private theorem box12112_26_gram959_run0_eq : (box12112_26_gram958_left.bind (run row12112Orientation.signs 18 0x865464818461546164515496958651828632653281325382865281526532613251322130)) = box12112_26_gram959_run0 := by decide +kernel

private theorem box12112_26_gram959_run : box12112_26_gram958_left.bind (run row12112Orientation.signs 18 0x865464818461546164515496958651828632653281325382865281526532613251322130) = box12112_26_gram959_run0 :=
  box12112_26_gram959_run0_eq

def box12112_26_gram959 : Tree 12 := .close 18 0x865464818461546164515496958651828632653281325382865281526532613251322130
private theorem box12112_26_gram959_checked : box12112_26_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram958_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram959_run (by decide +kernel)

private def box12112_26_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram958_right.bind (run row12112Orientation.signs 5 0x72838132513292712130))).map Grid.toRows)
private def box12112_26_gram960_run0 : Option (Grid 12) := box12112_26_gram960_run0Rows.map Grid.ofRows
private theorem box12112_26_gram960_run0_eq : (box12112_26_gram958_right.bind (run row12112Orientation.signs 5 0x72838132513292712130)) = box12112_26_gram960_run0 := by decide +kernel

private theorem box12112_26_gram960_run : box12112_26_gram958_right.bind (run row12112Orientation.signs 5 0x72838132513292712130) = box12112_26_gram960_run0 :=
  box12112_26_gram960_run0_eq

private def box12112_26_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram960_run0 0 0 3 6 (37794724737578) false).map Grid.toRows)
private def box12112_26_gram960_left : Option (Grid 12) := box12112_26_gram960_leftRows.map Grid.ofRows
private theorem box12112_26_gram960_left_eq : splitChild? row12112Orientation.signs box12112_26_gram960_run0 0 0 3 6 (37794724737578) false = box12112_26_gram960_left := by decide +kernel

private def box12112_26_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram960_run0 0 0 3 6 (37794724737578) true).map Grid.toRows)
private def box12112_26_gram960_right : Option (Grid 12) := box12112_26_gram960_rightRows.map Grid.ofRows
private theorem box12112_26_gram960_right_eq : splitChild? row12112Orientation.signs box12112_26_gram960_run0 0 0 3 6 (37794724737578) true = box12112_26_gram960_right := by decide +kernel

private def box12112_26_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram960_left.bind (run row12112Orientation.signs 32 0xb16464b3b463b372b172b43264818431432164804210b1a54285b563b263b372546140317283b2637263518281324391b160b376a194768391838163806365828632869093629071926191837063936290628632763261326032))).map Grid.toRows)
private def box12112_26_gram961_run0 : Option (Grid 12) := box12112_26_gram961_run0Rows.map Grid.ofRows
private theorem box12112_26_gram961_run0_eq : (box12112_26_gram960_left.bind (run row12112Orientation.signs 32 0xb16464b3b463b372b172b43264818431432164804210b1a54285b563b263b372546140317283b2637263518281324391b160b376a194768391838163806365828632869093629071926191837063936290628632763261326032)) = box12112_26_gram961_run0 := by decide +kernel

private def box12112_26_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram961_run0.bind (run row12112Orientation.signs 13 0xb16464b3b463b372b172b43264818431432164804210b1a54285))).map Grid.toRows)
private def box12112_26_gram961_run32 : Option (Grid 12) := box12112_26_gram961_run32Rows.map Grid.ofRows
private theorem box12112_26_gram961_run32_eq : (box12112_26_gram961_run0.bind (run row12112Orientation.signs 13 0xb16464b3b463b372b172b43264818431432164804210b1a54285)) = box12112_26_gram961_run32 := by decide +kernel

private theorem box12112_26_gram961_run : box12112_26_gram960_left.bind (run row12112Orientation.signs 45 0xb16464b3b463b372b172b43264818431432164804210b1a54285b563b263b372546140317283b2637263518281324391b160b376a194768391838163806365828632869093629071926191837063936290628632763261326032) = box12112_26_gram961_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb16464b3b463b372b172b43264818431432164804210b1a54285b563b263b372546140317283b2637263518281324391b160b376a194768391838163806365828632869093629071926191837063936290628632763261326032 box12112_26_gram961_run0_eq (box12112_26_gram961_run32_eq)

def box12112_26_gram961 : Tree 12 := .close 45 0xb16464b3b463b372b172b43264818431432164804210b1a54285b563b263b372546140317283b2637263518281324391b160b376a194768391838163806365828632869093629071926191837063936290628632763261326032
private theorem box12112_26_gram961_checked : box12112_26_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram960_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram961_run (by decide +kernel)

private def box12112_26_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram960_right.bind (run row12112Orientation.signs 18 0x768386909071918381638690907170639362926176839183b16393629062865261326032))).map Grid.toRows)
private def box12112_26_gram962_run0 : Option (Grid 12) := box12112_26_gram962_run0Rows.map Grid.ofRows
private theorem box12112_26_gram962_run0_eq : (box12112_26_gram960_right.bind (run row12112Orientation.signs 18 0x768386909071918381638690907170639362926176839183b16393629062865261326032)) = box12112_26_gram962_run0 := by decide +kernel

private theorem box12112_26_gram962_run : box12112_26_gram960_right.bind (run row12112Orientation.signs 18 0x768386909071918381638690907170639362926176839183b16393629062865261326032) = box12112_26_gram962_run0 :=
  box12112_26_gram962_run0_eq

private def box12112_26_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram962_run0 0 0 2 8 (-101251313512863) false).map Grid.toRows)
private def box12112_26_gram962_left : Option (Grid 12) := box12112_26_gram962_leftRows.map Grid.ofRows
private theorem box12112_26_gram962_left_eq : splitChild? row12112Orientation.signs box12112_26_gram962_run0 0 0 2 8 (-101251313512863) false = box12112_26_gram962_left := by decide +kernel

private def box12112_26_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram962_run0 0 0 2 8 (-101251313512863) true).map Grid.toRows)
private def box12112_26_gram962_right : Option (Grid 12) := box12112_26_gram962_rightRows.map Grid.ofRows
private theorem box12112_26_gram962_right_eq : splitChild? row12112Orientation.signs box12112_26_gram962_run0 0 0 2 8 (-101251313512863) true = box12112_26_gram962_right := by decide +kernel

private def box12112_26_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram962_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1947183b563b263a9825182b3728132b276a265768372839183726381636582538286328132))).map Grid.toRows)
private def box12112_26_gram963_run0 : Option (Grid 12) := box12112_26_gram963_run0Rows.map Grid.ofRows
private theorem box12112_26_gram963_run0_eq : (box12112_26_gram962_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1947183b563b263a9825182b3728132b276a265768372839183726381636582538286328132)) = box12112_26_gram963_run0 := by decide +kernel

private theorem box12112_26_gram963_run : box12112_26_gram962_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1947183b563b263a9825182b3728132b276a265768372839183726381636582538286328132) = box12112_26_gram963_run0 :=
  box12112_26_gram963_run0_eq

def box12112_26_gram963 : Tree 12 := .close 21 0x21b7b1a5a1947183b563b263a9825182b3728132b276a265768372839183726381636582538286328132
private theorem box12112_26_gram963_checked : box12112_26_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram962_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram963_run (by decide +kernel)

private def box12112_26_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram962_right.bind (run row12112Orientation.signs 14 0x54324281846154614251549684539582658253825182863281324391))).map Grid.toRows)
private def box12112_26_gram964_run0 : Option (Grid 12) := box12112_26_gram964_run0Rows.map Grid.ofRows
private theorem box12112_26_gram964_run0_eq : (box12112_26_gram962_right.bind (run row12112Orientation.signs 14 0x54324281846154614251549684539582658253825182863281324391)) = box12112_26_gram964_run0 := by decide +kernel

private theorem box12112_26_gram964_run : box12112_26_gram962_right.bind (run row12112Orientation.signs 14 0x54324281846154614251549684539582658253825182863281324391) = box12112_26_gram964_run0 :=
  box12112_26_gram964_run0_eq

def box12112_26_gram964 : Tree 12 := .close 14 0x54324281846154614251549684539582658253825182863281324391
private theorem box12112_26_gram964_checked : box12112_26_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram962_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram964_run (by decide +kernel)

def box12112_26_gram962 : Tree 12 := .split 18 0x768386909071918381638690907170639362926176839183b16393629062865261326032 2 8 (-101251313512863) box12112_26_gram963 box12112_26_gram964
private theorem box12112_26_gram962_checked : box12112_26_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram960_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram962_run box12112_26_gram962_left_eq box12112_26_gram962_right_eq box12112_26_gram963_checked box12112_26_gram964_checked

def box12112_26_gram960 : Tree 12 := .split 5 0x72838132513292712130 3 6 (37794724737578) box12112_26_gram961 box12112_26_gram962
private theorem box12112_26_gram960_checked : box12112_26_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram958_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram960_run box12112_26_gram960_left_eq box12112_26_gram960_right_eq box12112_26_gram961_checked box12112_26_gram962_checked

def box12112_26_gram958 : Tree 12 := .split 0 0x0 2 3 (83408941105231) box12112_26_gram959 box12112_26_gram960
private theorem box12112_26_gram958_checked : box12112_26_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram954_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram958_run box12112_26_gram958_left_eq box12112_26_gram958_right_eq box12112_26_gram959_checked box12112_26_gram960_checked

def box12112_26_gram954 : Tree 12 := .split 1 0x9362 2 8 (-106910469005981) box12112_26_gram955 box12112_26_gram958
private theorem box12112_26_gram954_checked : box12112_26_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram944_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram954_run box12112_26_gram954_left_eq box12112_26_gram954_right_eq box12112_26_gram955_checked box12112_26_gram958_checked

def box12112_26_gram944 : Tree 12 := .split 7 0x9271752172834253513272302130 3 6 (31898843939491) box12112_26_gram945 box12112_26_gram954
private theorem box12112_26_gram944_checked : box12112_26_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram932_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram944_run box12112_26_gram944_left_eq box12112_26_gram944_right_eq box12112_26_gram945_checked box12112_26_gram954_checked

def box12112_26_gram932 : Tree 12 := .split 0 0x0 2 3 (75447991247673) box12112_26_gram933 box12112_26_gram944
private theorem box12112_26_gram932_checked : box12112_26_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram931_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram932_run box12112_26_gram932_left_eq box12112_26_gram932_right_eq box12112_26_gram933_checked box12112_26_gram944_checked

private def box12112_26_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram931_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram965_run0 : Option (Grid 12) := box12112_26_gram965_run0Rows.map Grid.ofRows
private theorem box12112_26_gram965_run0_eq : (box12112_26_gram931_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram965_run0 := by decide +kernel

private theorem box12112_26_gram965_run : box12112_26_gram931_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram965_run0 :=
  box12112_26_gram965_run0_eq

private def box12112_26_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram965_run0 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram965_left : Option (Grid 12) := box12112_26_gram965_leftRows.map Grid.ofRows
private theorem box12112_26_gram965_left_eq : splitChild? row12112Orientation.signs box12112_26_gram965_run0 0 0 2 3 (75447991247673) false = box12112_26_gram965_left := by decide +kernel

private def box12112_26_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram965_run0 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram965_right : Option (Grid 12) := box12112_26_gram965_rightRows.map Grid.ofRows
private theorem box12112_26_gram965_right_eq : splitChild? row12112Orientation.signs box12112_26_gram965_run0 0 0 2 3 (75447991247673) true = box12112_26_gram965_right := by decide +kernel

private def box12112_26_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram965_left.bind (run row12112Orientation.signs 23 0x81428132428184614251213054969586328651868465826386326532638253826182865265328132613251322130))).map Grid.toRows)
private def box12112_26_gram966_run0 : Option (Grid 12) := box12112_26_gram966_run0Rows.map Grid.ofRows
private theorem box12112_26_gram966_run0_eq : (box12112_26_gram965_left.bind (run row12112Orientation.signs 23 0x81428132428184614251213054969586328651868465826386326532638253826182865265328132613251322130)) = box12112_26_gram966_run0 := by decide +kernel

private theorem box12112_26_gram966_run : box12112_26_gram965_left.bind (run row12112Orientation.signs 23 0x81428132428184614251213054969586328651868465826386326532638253826182865265328132613251322130) = box12112_26_gram966_run0 :=
  box12112_26_gram966_run0_eq

def box12112_26_gram966 : Tree 12 := .close 23 0x81428132428184614251213054969586328651868465826386326532638253826182865265328132613251322130
private theorem box12112_26_gram966_checked : box12112_26_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram965_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram966_run (by decide +kernel)

private def box12112_26_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram965_right.bind (run row12112Orientation.signs 14 0x86328673b2637632728372818132815251325382b162613272302130))).map Grid.toRows)
private def box12112_26_gram967_run0 : Option (Grid 12) := box12112_26_gram967_run0Rows.map Grid.ofRows
private theorem box12112_26_gram967_run0_eq : (box12112_26_gram965_right.bind (run row12112Orientation.signs 14 0x86328673b2637632728372818132815251325382b162613272302130)) = box12112_26_gram967_run0 := by decide +kernel

private theorem box12112_26_gram967_run : box12112_26_gram965_right.bind (run row12112Orientation.signs 14 0x86328673b2637632728372818132815251325382b162613272302130) = box12112_26_gram967_run0 :=
  box12112_26_gram967_run0_eq

private def box12112_26_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram967_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram967_left : Option (Grid 12) := box12112_26_gram967_leftRows.map Grid.ofRows
private theorem box12112_26_gram967_left_eq : splitChild? row12112Orientation.signs box12112_26_gram967_run0 0 0 3 6 (31898843939491) false = box12112_26_gram967_left := by decide +kernel

private def box12112_26_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram967_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram967_right : Option (Grid 12) := box12112_26_gram967_rightRows.map Grid.ofRows
private theorem box12112_26_gram967_right_eq : splitChild? row12112Orientation.signs box12112_26_gram967_run0 0 0 3 6 (31898843939491) true = box12112_26_gram967_right := by decide +kernel

private def box12112_26_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram967_left.bind (run row12112Orientation.signs 1 0xb372))).map Grid.toRows)
private def box12112_26_gram968_run0 : Option (Grid 12) := box12112_26_gram968_run0Rows.map Grid.ofRows
private theorem box12112_26_gram968_run0_eq : (box12112_26_gram967_left.bind (run row12112Orientation.signs 1 0xb372)) = box12112_26_gram968_run0 := by decide +kernel

private theorem box12112_26_gram968_run : box12112_26_gram967_left.bind (run row12112Orientation.signs 1 0xb372) = box12112_26_gram968_run0 :=
  box12112_26_gram968_run0_eq

private def box12112_26_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram968_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram968_left : Option (Grid 12) := box12112_26_gram968_leftRows.map Grid.ofRows
private theorem box12112_26_gram968_left_eq : splitChild? row12112Orientation.signs box12112_26_gram968_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram968_left := by decide +kernel

private def box12112_26_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram968_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram968_right : Option (Grid 12) := box12112_26_gram968_rightRows.map Grid.ofRows
private theorem box12112_26_gram968_right_eq : splitChild? row12112Orientation.signs box12112_26_gram968_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram968_right := by decide +kernel

private def box12112_26_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram968_left.bind (run row12112Orientation.signs 17 0xb263b387b873b863b387b873b863b387b873b863b387b873b863b38792867283b863))).map Grid.toRows)
private def box12112_26_gram969_run0 : Option (Grid 12) := box12112_26_gram969_run0Rows.map Grid.ofRows
private theorem box12112_26_gram969_run0_eq : (box12112_26_gram968_left.bind (run row12112Orientation.signs 17 0xb263b387b873b863b387b873b863b387b873b863b387b873b863b38792867283b863)) = box12112_26_gram969_run0 := by decide +kernel

private theorem box12112_26_gram969_run : box12112_26_gram968_left.bind (run row12112Orientation.signs 17 0xb263b387b873b863b387b873b863b387b873b863b387b873b863b38792867283b863) = box12112_26_gram969_run0 :=
  box12112_26_gram969_run0_eq

private def box12112_26_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram969_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram969_left : Option (Grid 12) := box12112_26_gram969_leftRows.map Grid.ofRows
private theorem box12112_26_gram969_left_eq : splitChild? row12112Orientation.signs box12112_26_gram969_run0 0 0 2 3 (83408941105231) false = box12112_26_gram969_left := by decide +kernel

private def box12112_26_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram969_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram969_right : Option (Grid 12) := box12112_26_gram969_rightRows.map Grid.ofRows
private theorem box12112_26_gram969_right_eq : splitChild? row12112Orientation.signs box12112_26_gram969_run0 0 0 2 3 (83408941105231) true = box12112_26_gram969_right := by decide +kernel

private def box12112_26_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram969_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130))).map Grid.toRows)
private def box12112_26_gram970_run0 : Option (Grid 12) := box12112_26_gram970_run0Rows.map Grid.ofRows
private theorem box12112_26_gram970_run0_eq : (box12112_26_gram969_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130)) = box12112_26_gram970_run0 := by decide +kernel

private theorem box12112_26_gram970_run : box12112_26_gram969_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130) = box12112_26_gram970_run0 :=
  box12112_26_gram970_run0_eq

def box12112_26_gram970 : Tree 12 := .close 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130
private theorem box12112_26_gram970_checked : box12112_26_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram969_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram970_run (by decide +kernel)

private def box12112_26_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram969_right.bind (run row12112Orientation.signs 18 0x618481648654648384536532438184615461431065825382518281326132513240212130))).map Grid.toRows)
private def box12112_26_gram971_run0 : Option (Grid 12) := box12112_26_gram971_run0Rows.map Grid.ofRows
private theorem box12112_26_gram971_run0_eq : (box12112_26_gram969_right.bind (run row12112Orientation.signs 18 0x618481648654648384536532438184615461431065825382518281326132513240212130)) = box12112_26_gram971_run0 := by decide +kernel

private theorem box12112_26_gram971_run : box12112_26_gram969_right.bind (run row12112Orientation.signs 18 0x618481648654648384536532438184615461431065825382518281326132513240212130) = box12112_26_gram971_run0 :=
  box12112_26_gram971_run0_eq

def box12112_26_gram971 : Tree 12 := .close 18 0x618481648654648384536532438184615461431065825382518281326132513240212130
private theorem box12112_26_gram971_checked : box12112_26_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram969_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram971_run (by decide +kernel)

def box12112_26_gram969 : Tree 12 := .split 17 0xb263b387b873b863b387b873b863b387b873b863b387b873b863b38792867283b863 2 3 (83408941105231) box12112_26_gram970 box12112_26_gram971
private theorem box12112_26_gram969_checked : box12112_26_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram968_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram969_run box12112_26_gram969_left_eq box12112_26_gram969_right_eq box12112_26_gram970_checked box12112_26_gram971_checked

private def box12112_26_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram968_right.bind (run row12112Orientation.signs 18 0x804242814081425184214298549695869286428584658163806365826182608286328132))).map Grid.toRows)
private def box12112_26_gram972_run0 : Option (Grid 12) := box12112_26_gram972_run0Rows.map Grid.ofRows
private theorem box12112_26_gram972_run0_eq : (box12112_26_gram968_right.bind (run row12112Orientation.signs 18 0x804242814081425184214298549695869286428584658163806365826182608286328132)) = box12112_26_gram972_run0 := by decide +kernel

private theorem box12112_26_gram972_run : box12112_26_gram968_right.bind (run row12112Orientation.signs 18 0x804242814081425184214298549695869286428584658163806365826182608286328132) = box12112_26_gram972_run0 :=
  box12112_26_gram972_run0_eq

def box12112_26_gram972 : Tree 12 := .close 18 0x804242814081425184214298549695869286428584658163806365826182608286328132
private theorem box12112_26_gram972_checked : box12112_26_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram972_run (by decide +kernel)

def box12112_26_gram968 : Tree 12 := .split 1 0xb372 2 8 (-84273847033509) box12112_26_gram969 box12112_26_gram972
private theorem box12112_26_gram968_checked : box12112_26_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram967_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram968_run box12112_26_gram968_left_eq box12112_26_gram968_right_eq box12112_26_gram969_checked box12112_26_gram972_checked

private def box12112_26_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram967_right.bind (run row12112Orientation.signs 32 0x6043408284624362845264814281408184314321431042104081403143b24251b387549695868465b873b863b26365325132b3875386b873b863b37265325386b263726365325386b376768381638063863261326032))).map Grid.toRows)
private def box12112_26_gram973_run0 : Option (Grid 12) := box12112_26_gram973_run0Rows.map Grid.ofRows
private theorem box12112_26_gram973_run0_eq : (box12112_26_gram967_right.bind (run row12112Orientation.signs 32 0x6043408284624362845264814281408184314321431042104081403143b24251b387549695868465b873b863b26365325132b3875386b873b863b37265325386b263726365325386b376768381638063863261326032)) = box12112_26_gram973_run0 := by decide +kernel

private def box12112_26_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram973_run0.bind (run row12112Orientation.signs 11 0x60434082846243628452648142814081843143214310))).map Grid.toRows)
private def box12112_26_gram973_run32 : Option (Grid 12) := box12112_26_gram973_run32Rows.map Grid.ofRows
private theorem box12112_26_gram973_run32_eq : (box12112_26_gram973_run0.bind (run row12112Orientation.signs 11 0x60434082846243628452648142814081843143214310)) = box12112_26_gram973_run32 := by decide +kernel

private theorem box12112_26_gram973_run : box12112_26_gram967_right.bind (run row12112Orientation.signs 43 0x6043408284624362845264814281408184314321431042104081403143b24251b387549695868465b873b863b26365325132b3875386b873b863b37265325386b263726365325386b376768381638063863261326032) = box12112_26_gram973_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6043408284624362845264814281408184314321431042104081403143b24251b387549695868465b873b863b26365325132b3875386b873b863b37265325386b263726365325386b376768381638063863261326032 box12112_26_gram973_run0_eq (box12112_26_gram973_run32_eq)

def box12112_26_gram973 : Tree 12 := .close 43 0x6043408284624362845264814281408184314321431042104081403143b24251b387549695868465b873b863b26365325132b3875386b873b863b37265325386b263726365325386b376768381638063863261326032
private theorem box12112_26_gram973_checked : box12112_26_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram967_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram973_run (by decide +kernel)

def box12112_26_gram967 : Tree 12 := .split 14 0x86328673b2637632728372818132815251325382b162613272302130 3 6 (31898843939491) box12112_26_gram968 box12112_26_gram973
private theorem box12112_26_gram967_checked : box12112_26_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram965_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram967_run box12112_26_gram967_left_eq box12112_26_gram967_right_eq box12112_26_gram968_checked box12112_26_gram973_checked

def box12112_26_gram965 : Tree 12 := .split 1 0x4285 2 3 (75447991247673) box12112_26_gram966 box12112_26_gram967
private theorem box12112_26_gram965_checked : box12112_26_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram931_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram965_run box12112_26_gram965_left_eq box12112_26_gram965_right_eq box12112_26_gram966_checked box12112_26_gram967_checked

def box12112_26_gram931 : Tree 12 := .split 4 0x5120506365326032 2 8 (-95592158019745) box12112_26_gram932 box12112_26_gram965
theorem box12112_26_gram931_checked : box12112_26_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram931_run box12112_26_gram931_left_eq box12112_26_gram931_right_eq box12112_26_gram932_checked box12112_26_gram965_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
