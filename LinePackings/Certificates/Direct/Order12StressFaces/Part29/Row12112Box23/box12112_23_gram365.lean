module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram364_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_23_gram365_run0 : Option (Grid 12) := box12112_23_gram365_run0Rows.map Grid.ofRows
private theorem box12112_23_gram365_run0_eq : (box12112_23_gram364_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_23_gram365_run0 := by decide +kernel

private theorem box12112_23_gram365_run : box12112_23_gram364_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_23_gram365_run0 :=
  box12112_23_gram365_run0_eq

private def box12112_23_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram365_run0 0 0 3 6 (-52174765499981) false).map Grid.toRows)
private def box12112_23_gram365_left : Option (Grid 12) := box12112_23_gram365_leftRows.map Grid.ofRows
private theorem box12112_23_gram365_left_eq : splitChild? row12112Orientation.signs box12112_23_gram365_run0 0 0 3 6 (-52174765499981) false = box12112_23_gram365_left := by decide +kernel

private def box12112_23_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram365_run0 0 0 3 6 (-52174765499981) true).map Grid.toRows)
private def box12112_23_gram365_right : Option (Grid 12) := box12112_23_gram365_rightRows.map Grid.ofRows
private theorem box12112_23_gram365_right_eq : splitChild? row12112Orientation.signs box12112_23_gram365_run0 0 0 3 6 (-52174765499981) true = box12112_23_gram365_right := by decide +kernel

private def box12112_23_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram365_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_23_gram366_run0 : Option (Grid 12) := box12112_23_gram366_run0Rows.map Grid.ofRows
private theorem box12112_23_gram366_run0_eq : (box12112_23_gram365_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_23_gram366_run0 := by decide +kernel

private theorem box12112_23_gram366_run : box12112_23_gram365_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_23_gram366_run0 :=
  box12112_23_gram366_run0_eq

private def box12112_23_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram366_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram366_left : Option (Grid 12) := box12112_23_gram366_leftRows.map Grid.ofRows
private theorem box12112_23_gram366_left_eq : splitChild? row12112Orientation.signs box12112_23_gram366_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram366_left := by decide +kernel

private def box12112_23_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram366_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram366_right : Option (Grid 12) := box12112_23_gram366_rightRows.map Grid.ofRows
private theorem box12112_23_gram366_right_eq : splitChild? row12112Orientation.signs box12112_23_gram366_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram366_right := by decide +kernel

private theorem box12112_23_gram367_run : box12112_23_gram366_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram366_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram366_left

private def box12112_23_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram366_left 0 0 2 3 (42023451933611) false).map Grid.toRows)
private def box12112_23_gram367_left : Option (Grid 12) := box12112_23_gram367_leftRows.map Grid.ofRows
private theorem box12112_23_gram367_left_eq : splitChild? row12112Orientation.signs box12112_23_gram366_left 0 0 2 3 (42023451933611) false = box12112_23_gram367_left := by decide +kernel

private def box12112_23_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram366_left 0 0 2 3 (42023451933611) true).map Grid.toRows)
private def box12112_23_gram367_right : Option (Grid 12) := box12112_23_gram367_rightRows.map Grid.ofRows
private theorem box12112_23_gram367_right_eq : splitChild? row12112Orientation.signs box12112_23_gram366_left 0 0 2 3 (42023451933611) true = box12112_23_gram367_right := by decide +kernel

private def box12112_23_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram367_left.bind (run row12112Orientation.signs 17 0x40314310403143104031431040314310403143818132728381635382863261322130))).map Grid.toRows)
private def box12112_23_gram368_run0 : Option (Grid 12) := box12112_23_gram368_run0Rows.map Grid.ofRows
private theorem box12112_23_gram368_run0_eq : (box12112_23_gram367_left.bind (run row12112Orientation.signs 17 0x40314310403143104031431040314310403143818132728381635382863261322130)) = box12112_23_gram368_run0 := by decide +kernel

private theorem box12112_23_gram368_run : box12112_23_gram367_left.bind (run row12112Orientation.signs 17 0x40314310403143104031431040314310403143818132728381635382863261322130) = box12112_23_gram368_run0 :=
  box12112_23_gram368_run0_eq

private def box12112_23_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram368_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram368_left : Option (Grid 12) := box12112_23_gram368_leftRows.map Grid.ofRows
private theorem box12112_23_gram368_left_eq : splitChild? row12112Orientation.signs box12112_23_gram368_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram368_left := by decide +kernel

private def box12112_23_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram368_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram368_right : Option (Grid 12) := box12112_23_gram368_rightRows.map Grid.ofRows
private theorem box12112_23_gram368_right_eq : splitChild? row12112Orientation.signs box12112_23_gram368_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram368_right := by decide +kernel

private def box12112_23_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram368_left.bind (run row12112Orientation.signs 9 0x423142969283936264809286863260328431))).map Grid.toRows)
private def box12112_23_gram369_run0 : Option (Grid 12) := box12112_23_gram369_run0Rows.map Grid.ofRows
private theorem box12112_23_gram369_run0_eq : (box12112_23_gram368_left.bind (run row12112Orientation.signs 9 0x423142969283936264809286863260328431)) = box12112_23_gram369_run0 := by decide +kernel

private theorem box12112_23_gram369_run : box12112_23_gram368_left.bind (run row12112Orientation.signs 9 0x423142969283936264809286863260328431) = box12112_23_gram369_run0 :=
  box12112_23_gram369_run0_eq

private def box12112_23_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram369_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram369_left : Option (Grid 12) := box12112_23_gram369_leftRows.map Grid.ofRows
private theorem box12112_23_gram369_left_eq : splitChild? row12112Orientation.signs box12112_23_gram369_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram369_left := by decide +kernel

private def box12112_23_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram369_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram369_right : Option (Grid 12) := box12112_23_gram369_rightRows.map Grid.ofRows
private theorem box12112_23_gram369_right_eq : splitChild? row12112Orientation.signs box12112_23_gram369_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram369_right := by decide +kernel

private def box12112_23_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram369_left.bind (run row12112Orientation.signs 10 0x8296927692857683728395639582658253828632))).map Grid.toRows)
private def box12112_23_gram370_run0 : Option (Grid 12) := box12112_23_gram370_run0Rows.map Grid.ofRows
private theorem box12112_23_gram370_run0_eq : (box12112_23_gram369_left.bind (run row12112Orientation.signs 10 0x8296927692857683728395639582658253828632)) = box12112_23_gram370_run0 := by decide +kernel

private theorem box12112_23_gram370_run : box12112_23_gram369_left.bind (run row12112Orientation.signs 10 0x8296927692857683728395639582658253828632) = box12112_23_gram370_run0 :=
  box12112_23_gram370_run0_eq

def box12112_23_gram370 : Tree 12 := .close 10 0x8296927692857683728395639582658253828632
private theorem box12112_23_gram370_checked : box12112_23_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram370_run (by decide +kernel)

private def box12112_23_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram369_right.bind (run row12112Orientation.signs 14 0x81648163614364824382843243814281843143214296928686328132))).map Grid.toRows)
private def box12112_23_gram371_run0 : Option (Grid 12) := box12112_23_gram371_run0Rows.map Grid.ofRows
private theorem box12112_23_gram371_run0_eq : (box12112_23_gram369_right.bind (run row12112Orientation.signs 14 0x81648163614364824382843243814281843143214296928686328132)) = box12112_23_gram371_run0 := by decide +kernel

private theorem box12112_23_gram371_run : box12112_23_gram369_right.bind (run row12112Orientation.signs 14 0x81648163614364824382843243814281843143214296928686328132) = box12112_23_gram371_run0 :=
  box12112_23_gram371_run0_eq

def box12112_23_gram371 : Tree 12 := .close 14 0x81648163614364824382843243814281843143214296928686328132
private theorem box12112_23_gram371_checked : box12112_23_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram371_run (by decide +kernel)

def box12112_23_gram369 : Tree 12 := .split 9 0x423142969283936264809286863260328431 2 8 (-105745263104633) box12112_23_gram370 box12112_23_gram371
private theorem box12112_23_gram369_checked : box12112_23_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram368_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram369_run box12112_23_gram369_left_eq box12112_23_gram369_right_eq box12112_23_gram370_checked box12112_23_gram371_checked

private def box12112_23_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram368_right.bind (run row12112Orientation.signs 32 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310b387b873b863b2634031b387b873b863b387b873b8634310b387b873b863b372423142969283b263b372936264809286b2767683863265326032843140314310))).map Grid.toRows)
private def box12112_23_gram372_run0 : Option (Grid 12) := box12112_23_gram372_run0Rows.map Grid.ofRows
private theorem box12112_23_gram372_run0_eq : (box12112_23_gram368_right.bind (run row12112Orientation.signs 32 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310b387b873b863b2634031b387b873b863b387b873b8634310b387b873b863b372423142969283b263b372936264809286b2767683863265326032843140314310)) = box12112_23_gram372_run0 := by decide +kernel

private def box12112_23_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram372_run0.bind (run row12112Orientation.signs 32 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310))).map Grid.toRows)
private def box12112_23_gram372_run32 : Option (Grid 12) := box12112_23_gram372_run32Rows.map Grid.ofRows
private theorem box12112_23_gram372_run32_eq : (box12112_23_gram372_run0.bind (run row12112Orientation.signs 32 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310)) = box12112_23_gram372_run32 := by decide +kernel

private def box12112_23_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram372_run32.bind (run row12112Orientation.signs 4 0x42b3b26342634253))).map Grid.toRows)
private def box12112_23_gram372_run64 : Option (Grid 12) := box12112_23_gram372_run64Rows.map Grid.ofRows
private theorem box12112_23_gram372_run64_eq : (box12112_23_gram372_run32.bind (run row12112Orientation.signs 4 0x42b3b26342634253)) = box12112_23_gram372_run64 := by decide +kernel

private theorem box12112_23_gram372_run : box12112_23_gram368_right.bind (run row12112Orientation.signs 68 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310b387b873b863b2634031b387b873b863b387b873b8634310b387b873b863b372423142969283b263b372936264809286b2767683863265326032843140314310) = box12112_23_gram372_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310b387b873b863b2634031b387b873b863b387b873b8634310b387b873b863b372423142969283b263b372936264809286b2767683863265326032843140314310 box12112_23_gram372_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310 box12112_23_gram372_run32_eq (box12112_23_gram372_run64_eq))

def box12112_23_gram372 : Tree 12 := .close 68 0x42b3b2634263425343b2432154bab387b873b26342636453425343b2b832b532b432432154bab387b873b263426364534253b832b532b43254bab387b873b863b563b263b4324310b387b873b863b2634031b387b873b863b387b873b8634310b387b873b863b372423142969283b263b372936264809286b2767683863265326032843140314310
private theorem box12112_23_gram372_checked : box12112_23_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram372_run (by decide +kernel)

def box12112_23_gram368 : Tree 12 := .split 17 0x40314310403143104031431040314310403143818132728381635382863261322130 3 6 (-64010941841876) box12112_23_gram369 box12112_23_gram372
private theorem box12112_23_gram368_checked : box12112_23_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram368_run box12112_23_gram368_left_eq box12112_23_gram368_right_eq box12112_23_gram369_checked box12112_23_gram372_checked

private def box12112_23_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram367_right.bind (run row12112Orientation.signs 9 0x928393625132927172835382516261322130))).map Grid.toRows)
private def box12112_23_gram373_run0 : Option (Grid 12) := box12112_23_gram373_run0Rows.map Grid.ofRows
private theorem box12112_23_gram373_run0_eq : (box12112_23_gram367_right.bind (run row12112Orientation.signs 9 0x928393625132927172835382516261322130)) = box12112_23_gram373_run0 := by decide +kernel

private theorem box12112_23_gram373_run : box12112_23_gram367_right.bind (run row12112Orientation.signs 9 0x928393625132927172835382516261322130) = box12112_23_gram373_run0 :=
  box12112_23_gram373_run0_eq

private def box12112_23_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram373_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram373_left : Option (Grid 12) := box12112_23_gram373_leftRows.map Grid.ofRows
private theorem box12112_23_gram373_left_eq : splitChild? row12112Orientation.signs box12112_23_gram373_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram373_left := by decide +kernel

private def box12112_23_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram373_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram373_right : Option (Grid 12) := box12112_23_gram373_rightRows.map Grid.ofRows
private theorem box12112_23_gram373_right_eq : splitChild? row12112Orientation.signs box12112_23_gram373_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram373_right := by decide +kernel

private def box12112_23_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram373_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532))).map Grid.toRows)
private def box12112_23_gram374_run0 : Option (Grid 12) := box12112_23_gram374_run0Rows.map Grid.ofRows
private theorem box12112_23_gram374_run0_eq : (box12112_23_gram373_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532)) = box12112_23_gram374_run0 := by decide +kernel

private theorem box12112_23_gram374_run : box12112_23_gram373_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532) = box12112_23_gram374_run0 :=
  box12112_23_gram374_run0_eq

def box12112_23_gram374 : Tree 12 := .close 11 0x98628652659882969286928595639562936286326532
private theorem box12112_23_gram374_checked : box12112_23_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram374_run (by decide +kernel)

private def box12112_23_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram373_right.bind (run row12112Orientation.signs 3 0x926393626532))).map Grid.toRows)
private def box12112_23_gram375_run0 : Option (Grid 12) := box12112_23_gram375_run0Rows.map Grid.ofRows
private theorem box12112_23_gram375_run0_eq : (box12112_23_gram373_right.bind (run row12112Orientation.signs 3 0x926393626532)) = box12112_23_gram375_run0 := by decide +kernel

private theorem box12112_23_gram375_run : box12112_23_gram373_right.bind (run row12112Orientation.signs 3 0x926393626532) = box12112_23_gram375_run0 :=
  box12112_23_gram375_run0_eq

private def box12112_23_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram375_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram375_left : Option (Grid 12) := box12112_23_gram375_leftRows.map Grid.ofRows
private theorem box12112_23_gram375_left_eq : splitChild? row12112Orientation.signs box12112_23_gram375_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram375_left := by decide +kernel

private def box12112_23_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram375_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram375_right : Option (Grid 12) := box12112_23_gram375_rightRows.map Grid.ofRows
private theorem box12112_23_gram375_right_eq : splitChild? row12112Orientation.signs box12112_23_gram375_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram375_right := by decide +kernel

private def box12112_23_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram375_left.bind (run row12112Orientation.signs 6 0x829692869285956395828632))).map Grid.toRows)
private def box12112_23_gram376_run0 : Option (Grid 12) := box12112_23_gram376_run0Rows.map Grid.ofRows
private theorem box12112_23_gram376_run0_eq : (box12112_23_gram375_left.bind (run row12112Orientation.signs 6 0x829692869285956395828632)) = box12112_23_gram376_run0 := by decide +kernel

private theorem box12112_23_gram376_run : box12112_23_gram375_left.bind (run row12112Orientation.signs 6 0x829692869285956395828632) = box12112_23_gram376_run0 :=
  box12112_23_gram376_run0_eq

def box12112_23_gram376 : Tree 12 := .close 6 0x829692869285956395828632
private theorem box12112_23_gram376_checked : box12112_23_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram376_run (by decide +kernel)

private def box12112_23_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram375_right.bind (run row12112Orientation.signs 20 0x61946482918284524231431042514031549695639582936243819286428565825382518286328132))).map Grid.toRows)
private def box12112_23_gram377_run0 : Option (Grid 12) := box12112_23_gram377_run0Rows.map Grid.ofRows
private theorem box12112_23_gram377_run0_eq : (box12112_23_gram375_right.bind (run row12112Orientation.signs 20 0x61946482918284524231431042514031549695639582936243819286428565825382518286328132)) = box12112_23_gram377_run0 := by decide +kernel

private theorem box12112_23_gram377_run : box12112_23_gram375_right.bind (run row12112Orientation.signs 20 0x61946482918284524231431042514031549695639582936243819286428565825382518286328132) = box12112_23_gram377_run0 :=
  box12112_23_gram377_run0_eq

def box12112_23_gram377 : Tree 12 := .close 20 0x61946482918284524231431042514031549695639582936243819286428565825382518286328132
private theorem box12112_23_gram377_checked : box12112_23_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram377_run (by decide +kernel)

def box12112_23_gram375 : Tree 12 := .split 3 0x926393626532 2 8 (-105745263104633) box12112_23_gram376 box12112_23_gram377
private theorem box12112_23_gram375_checked : box12112_23_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram375_run box12112_23_gram375_left_eq box12112_23_gram375_right_eq box12112_23_gram376_checked box12112_23_gram377_checked

def box12112_23_gram373 : Tree 12 := .split 9 0x928393625132927172835382516261322130 3 6 (-64010941841876) box12112_23_gram374 box12112_23_gram375
private theorem box12112_23_gram373_checked : box12112_23_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram373_run box12112_23_gram373_left_eq box12112_23_gram373_right_eq box12112_23_gram374_checked box12112_23_gram375_checked

def box12112_23_gram367 : Tree 12 := .split 0 0x0 2 3 (42023451933611) box12112_23_gram368 box12112_23_gram373
private theorem box12112_23_gram367_checked : box12112_23_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram367_run box12112_23_gram367_left_eq box12112_23_gram367_right_eq box12112_23_gram368_checked box12112_23_gram373_checked

private def box12112_23_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram366_right.bind (run row12112Orientation.signs 4 0x9286863242858652))).map Grid.toRows)
private def box12112_23_gram378_run0 : Option (Grid 12) := box12112_23_gram378_run0Rows.map Grid.ofRows
private theorem box12112_23_gram378_run0_eq : (box12112_23_gram366_right.bind (run row12112Orientation.signs 4 0x9286863242858652)) = box12112_23_gram378_run0 := by decide +kernel

private theorem box12112_23_gram378_run : box12112_23_gram366_right.bind (run row12112Orientation.signs 4 0x9286863242858652) = box12112_23_gram378_run0 :=
  box12112_23_gram378_run0_eq

private def box12112_23_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram378_run0 0 0 2 3 (42023451933611) false).map Grid.toRows)
private def box12112_23_gram378_left : Option (Grid 12) := box12112_23_gram378_leftRows.map Grid.ofRows
private theorem box12112_23_gram378_left_eq : splitChild? row12112Orientation.signs box12112_23_gram378_run0 0 0 2 3 (42023451933611) false = box12112_23_gram378_left := by decide +kernel

private def box12112_23_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram378_run0 0 0 2 3 (42023451933611) true).map Grid.toRows)
private def box12112_23_gram378_right : Option (Grid 12) := box12112_23_gram378_rightRows.map Grid.ofRows
private theorem box12112_23_gram378_right_eq : splitChild? row12112Orientation.signs box12112_23_gram378_run0 0 0 2 3 (42023451933611) true = box12112_23_gram378_right := by decide +kernel

private def box12112_23_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram378_left.bind (run row12112Orientation.signs 26 0x81648432648142818431423164802180431042964381403181326132438121809283936281329283816393628632613280322130))).map Grid.toRows)
private def box12112_23_gram379_run0 : Option (Grid 12) := box12112_23_gram379_run0Rows.map Grid.ofRows
private theorem box12112_23_gram379_run0_eq : (box12112_23_gram378_left.bind (run row12112Orientation.signs 26 0x81648432648142818431423164802180431042964381403181326132438121809283936281329283816393628632613280322130)) = box12112_23_gram379_run0 := by decide +kernel

private theorem box12112_23_gram379_run : box12112_23_gram378_left.bind (run row12112Orientation.signs 26 0x81648432648142818431423164802180431042964381403181326132438121809283936281329283816393628632613280322130) = box12112_23_gram379_run0 :=
  box12112_23_gram379_run0_eq

def box12112_23_gram379 : Tree 12 := .close 26 0x81648432648142818431423164802180431042964381403181326132438121809283936281329283816393628632613280322130
private theorem box12112_23_gram379_checked : box12112_23_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram378_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram379_run (by decide +kernel)

private def box12112_23_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram378_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_23_gram380_run0 : Option (Grid 12) := box12112_23_gram380_run0Rows.map Grid.ofRows
private theorem box12112_23_gram380_run0_eq : (box12112_23_gram378_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_23_gram380_run0 := by decide +kernel

private theorem box12112_23_gram380_run : box12112_23_gram378_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_23_gram380_run0 :=
  box12112_23_gram380_run0_eq

def box12112_23_gram380 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_23_gram380_checked : box12112_23_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram378_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram380_run (by decide +kernel)

def box12112_23_gram378 : Tree 12 := .split 4 0x9286863242858652 2 3 (42023451933611) box12112_23_gram379 box12112_23_gram380
private theorem box12112_23_gram378_checked : box12112_23_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram378_run box12112_23_gram378_left_eq box12112_23_gram378_right_eq box12112_23_gram379_checked box12112_23_gram380_checked

def box12112_23_gram366 : Tree 12 := .split 3 0x6130b2636032 2 8 (-94359057447180) box12112_23_gram367 box12112_23_gram378
private theorem box12112_23_gram366_checked : box12112_23_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram365_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram366_run box12112_23_gram366_left_eq box12112_23_gram366_right_eq box12112_23_gram367_checked box12112_23_gram378_checked

private def box12112_23_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram365_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_23_gram381_run0 : Option (Grid 12) := box12112_23_gram381_run0Rows.map Grid.ofRows
private theorem box12112_23_gram381_run0_eq : (box12112_23_gram365_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_23_gram381_run0 := by decide +kernel

private theorem box12112_23_gram381_run : box12112_23_gram365_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_23_gram381_run0 :=
  box12112_23_gram381_run0_eq

private def box12112_23_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram381_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram381_left : Option (Grid 12) := box12112_23_gram381_leftRows.map Grid.ofRows
private theorem box12112_23_gram381_left_eq : splitChild? row12112Orientation.signs box12112_23_gram381_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram381_left := by decide +kernel

private def box12112_23_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram381_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram381_right : Option (Grid 12) := box12112_23_gram381_rightRows.map Grid.ofRows
private theorem box12112_23_gram381_right_eq : splitChild? row12112Orientation.signs box12112_23_gram381_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram381_right := by decide +kernel

private theorem box12112_23_gram382_run : box12112_23_gram381_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram381_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram381_left

private def box12112_23_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram381_left 0 0 2 3 (42023451933611) false).map Grid.toRows)
private def box12112_23_gram382_left : Option (Grid 12) := box12112_23_gram382_leftRows.map Grid.ofRows
private theorem box12112_23_gram382_left_eq : splitChild? row12112Orientation.signs box12112_23_gram381_left 0 0 2 3 (42023451933611) false = box12112_23_gram382_left := by decide +kernel

private def box12112_23_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram381_left 0 0 2 3 (42023451933611) true).map Grid.toRows)
private def box12112_23_gram382_right : Option (Grid 12) := box12112_23_gram382_rightRows.map Grid.ofRows
private theorem box12112_23_gram382_right_eq : splitChild? row12112Orientation.signs box12112_23_gram381_left 0 0 2 3 (42023451933611) true = box12112_23_gram382_right := by decide +kernel

private def box12112_23_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram382_left.bind (run row12112Orientation.signs 32 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310b3875386b873b263b83265324031b387b873b263b372b8324381b3879283b873b173b863b263b372936281329286b27676837283816351628632613260322130))).map Grid.toRows)
private def box12112_23_gram383_run0 : Option (Grid 12) := box12112_23_gram383_run0Rows.map Grid.ofRows
private theorem box12112_23_gram383_run0_eq : (box12112_23_gram382_left.bind (run row12112Orientation.signs 32 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310b3875386b873b263b83265324031b387b873b263b372b8324381b3879283b873b173b863b263b372936281329286b27676837283816351628632613260322130)) = box12112_23_gram383_run0 := by decide +kernel

private def box12112_23_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram383_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310))).map Grid.toRows)
private def box12112_23_gram383_run32 : Option (Grid 12) := box12112_23_gram383_run32Rows.map Grid.ofRows
private theorem box12112_23_gram383_run32_eq : (box12112_23_gram383_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310)) = box12112_23_gram383_run32 := by decide +kernel

private def box12112_23_gram383_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram383_run32.bind (run row12112Orientation.signs 14 0xb1a4a154b463645343b2b13251324231432154bab387429653869286))).map Grid.toRows)
private def box12112_23_gram383_run64 : Option (Grid 12) := box12112_23_gram383_run64Rows.map Grid.ofRows
private theorem box12112_23_gram383_run64_eq : (box12112_23_gram383_run32.bind (run row12112Orientation.signs 14 0xb1a4a154b463645343b2b13251324231432154bab387429653869286)) = box12112_23_gram383_run64 := by decide +kernel

private theorem box12112_23_gram383_run : box12112_23_gram382_left.bind (run row12112Orientation.signs 78 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310b3875386b873b263b83265324031b387b873b263b372b8324381b3879283b873b173b863b263b372936281329286b27676837283816351628632613260322130) = box12112_23_gram383_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310b3875386b873b263b83265324031b387b873b263b372b8324381b3879283b873b173b863b263b372936281329286b27676837283816351628632613260322130 box12112_23_gram383_run0_eq (run_from_eq row12112Orientation.signs 32 14 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310 box12112_23_gram383_run32_eq (box12112_23_gram383_run64_eq))

def box12112_23_gram383 : Tree 12 := .close 78 0xb1a4a154b463645343b2b13251324231432154bab38742965386928686b3b873b2635163b4536453b832b5326532431054bab387538686b3b873b263b832b5326532b43240314310b38742965386b873b263b8326532403164804310b3875386b873b263b83265324031b387b873b263b372b8324381b3879283b873b173b863b263b372936281329286b27676837283816351628632613260322130
private theorem box12112_23_gram383_checked : box12112_23_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram382_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram383_run (by decide +kernel)

private def box12112_23_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram382_right.bind (run row12112Orientation.signs 5 0x7283b162516261322130))).map Grid.toRows)
private def box12112_23_gram384_run0 : Option (Grid 12) := box12112_23_gram384_run0Rows.map Grid.ofRows
private theorem box12112_23_gram384_run0_eq : (box12112_23_gram382_right.bind (run row12112Orientation.signs 5 0x7283b162516261322130)) = box12112_23_gram384_run0 := by decide +kernel

private theorem box12112_23_gram384_run : box12112_23_gram382_right.bind (run row12112Orientation.signs 5 0x7283b162516261322130) = box12112_23_gram384_run0 :=
  box12112_23_gram384_run0_eq

private def box12112_23_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram384_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram384_left : Option (Grid 12) := box12112_23_gram384_leftRows.map Grid.ofRows
private theorem box12112_23_gram384_left_eq : splitChild? row12112Orientation.signs box12112_23_gram384_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram384_left := by decide +kernel

private def box12112_23_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram384_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram384_right : Option (Grid 12) := box12112_23_gram384_rightRows.map Grid.ofRows
private theorem box12112_23_gram384_right_eq : splitChild? row12112Orientation.signs box12112_23_gram384_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram384_right := by decide +kernel

private def box12112_23_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram384_left.bind (run row12112Orientation.signs 4 0xb276768386326032))).map Grid.toRows)
private def box12112_23_gram385_run0 : Option (Grid 12) := box12112_23_gram385_run0Rows.map Grid.ofRows
private theorem box12112_23_gram385_run0_eq : (box12112_23_gram384_left.bind (run row12112Orientation.signs 4 0xb276768386326032)) = box12112_23_gram385_run0 := by decide +kernel

private theorem box12112_23_gram385_run : box12112_23_gram384_left.bind (run row12112Orientation.signs 4 0xb276768386326032) = box12112_23_gram385_run0 :=
  box12112_23_gram385_run0_eq

private def box12112_23_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram385_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram385_left : Option (Grid 12) := box12112_23_gram385_leftRows.map Grid.ofRows
private theorem box12112_23_gram385_left_eq : splitChild? row12112Orientation.signs box12112_23_gram385_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram385_left := by decide +kernel

private def box12112_23_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram385_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram385_right : Option (Grid 12) := box12112_23_gram385_rightRows.map Grid.ofRows
private theorem box12112_23_gram385_right_eq : splitChild? row12112Orientation.signs box12112_23_gram385_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram385_right := by decide +kernel

private def box12112_23_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram385_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3729286728365828632))).map Grid.toRows)
private def box12112_23_gram386_run0 : Option (Grid 12) := box12112_23_gram386_run0Rows.map Grid.ofRows
private theorem box12112_23_gram386_run0_eq : (box12112_23_gram385_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3729286728365828632)) = box12112_23_gram386_run0 := by decide +kernel

private theorem box12112_23_gram386_run : box12112_23_gram385_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3729286728365828632) = box12112_23_gram386_run0 :=
  box12112_23_gram386_run0_eq

private def box12112_23_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram386_run0 0 0 2 3 (50014266149186) false).map Grid.toRows)
private def box12112_23_gram386_left : Option (Grid 12) := box12112_23_gram386_leftRows.map Grid.ofRows
private theorem box12112_23_gram386_left_eq : splitChild? row12112Orientation.signs box12112_23_gram386_run0 0 0 2 3 (50014266149186) false = box12112_23_gram386_left := by decide +kernel

private def box12112_23_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram386_run0 0 0 2 3 (50014266149186) true).map Grid.toRows)
private def box12112_23_gram386_right : Option (Grid 12) := box12112_23_gram386_rightRows.map Grid.ofRows
private theorem box12112_23_gram386_right_eq : splitChild? row12112Orientation.signs box12112_23_gram386_run0 0 0 2 3 (50014266149186) true = box12112_23_gram386_right := by decide +kernel

private def box12112_23_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram386_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2636582538291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_23_gram387_run0 : Option (Grid 12) := box12112_23_gram387_run0Rows.map Grid.ofRows
private theorem box12112_23_gram387_run0_eq : (box12112_23_gram386_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2636582538291825182b37286328132713251322130)) = box12112_23_gram387_run0 := by decide +kernel

private theorem box12112_23_gram387_run : box12112_23_gram386_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2636582538291825182b37286328132713251322130) = box12112_23_gram387_run0 :=
  box12112_23_gram387_run0_eq

def box12112_23_gram387 : Tree 12 := .close 15 0x21b7b1a5a194b563b2636582538291825182b37286328132713251322130
private theorem box12112_23_gram387_checked : box12112_23_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram387_run (by decide +kernel)

private def box12112_23_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram386_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130))).map Grid.toRows)
private def box12112_23_gram388_run0 : Option (Grid 12) := box12112_23_gram388_run0Rows.map Grid.ofRows
private theorem box12112_23_gram388_run0_eq : (box12112_23_gram386_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130)) = box12112_23_gram388_run0 := by decide +kernel

private theorem box12112_23_gram388_run : box12112_23_gram386_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130) = box12112_23_gram388_run0 :=
  box12112_23_gram388_run0_eq

def box12112_23_gram388 : Tree 12 := .close 15 0x21b7b1a5a1947283b563b263538291825182b37265328132713251322130
private theorem box12112_23_gram388_checked : box12112_23_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram388_run (by decide +kernel)

def box12112_23_gram386 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b3729286728365828632 2 3 (50014266149186) box12112_23_gram387 box12112_23_gram388
private theorem box12112_23_gram386_checked : box12112_23_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram386_run box12112_23_gram386_left_eq box12112_23_gram386_right_eq box12112_23_gram387_checked box12112_23_gram388_checked

private def box12112_23_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram385_right.bind (run row12112Orientation.signs 16 0x4381846143616480619484534031648043104031438153829182863281328032))).map Grid.toRows)
private def box12112_23_gram389_run0 : Option (Grid 12) := box12112_23_gram389_run0Rows.map Grid.ofRows
private theorem box12112_23_gram389_run0_eq : (box12112_23_gram385_right.bind (run row12112Orientation.signs 16 0x4381846143616480619484534031648043104031438153829182863281328032)) = box12112_23_gram389_run0 := by decide +kernel

private theorem box12112_23_gram389_run : box12112_23_gram385_right.bind (run row12112Orientation.signs 16 0x4381846143616480619484534031648043104031438153829182863281328032) = box12112_23_gram389_run0 :=
  box12112_23_gram389_run0_eq

def box12112_23_gram389 : Tree 12 := .close 16 0x4381846143616480619484534031648043104031438153829182863281328032
private theorem box12112_23_gram389_checked : box12112_23_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram389_run (by decide +kernel)

def box12112_23_gram385 : Tree 12 := .split 4 0xb276768386326032 2 8 (-105745263104633) box12112_23_gram386 box12112_23_gram389
private theorem box12112_23_gram385_checked : box12112_23_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram385_run box12112_23_gram385_left_eq box12112_23_gram385_right_eq box12112_23_gram386_checked box12112_23_gram389_checked

private def box12112_23_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram384_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276768386326532))).map Grid.toRows)
private def box12112_23_gram390_run0 : Option (Grid 12) := box12112_23_gram390_run0Rows.map Grid.ofRows
private theorem box12112_23_gram390_run0_eq : (box12112_23_gram384_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276768386326532)) = box12112_23_gram390_run0 := by decide +kernel

private theorem box12112_23_gram390_run : box12112_23_gram384_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276768386326532) = box12112_23_gram390_run0 :=
  box12112_23_gram390_run0_eq

private def box12112_23_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram390_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram390_left : Option (Grid 12) := box12112_23_gram390_leftRows.map Grid.ofRows
private theorem box12112_23_gram390_left_eq : splitChild? row12112Orientation.signs box12112_23_gram390_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram390_left := by decide +kernel

private def box12112_23_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram390_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram390_right : Option (Grid 12) := box12112_23_gram390_rightRows.map Grid.ofRows
private theorem box12112_23_gram390_right_eq : splitChild? row12112Orientation.signs box12112_23_gram390_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram390_right := by decide +kernel

private def box12112_23_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram390_left.bind (run row12112Orientation.signs 13 0xa285a8b5b873b563b372b832b263b372b263b372653272835382))).map Grid.toRows)
private def box12112_23_gram391_run0 : Option (Grid 12) := box12112_23_gram391_run0Rows.map Grid.ofRows
private theorem box12112_23_gram391_run0_eq : (box12112_23_gram390_left.bind (run row12112Orientation.signs 13 0xa285a8b5b873b563b372b832b263b372b263b372653272835382)) = box12112_23_gram391_run0 := by decide +kernel

private theorem box12112_23_gram391_run : box12112_23_gram390_left.bind (run row12112Orientation.signs 13 0xa285a8b5b873b563b372b832b263b372b263b372653272835382) = box12112_23_gram391_run0 :=
  box12112_23_gram391_run0_eq

private def box12112_23_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram391_run0 0 0 2 3 (50014266149186) false).map Grid.toRows)
private def box12112_23_gram391_left : Option (Grid 12) := box12112_23_gram391_leftRows.map Grid.ofRows
private theorem box12112_23_gram391_left_eq : splitChild? row12112Orientation.signs box12112_23_gram391_run0 0 0 2 3 (50014266149186) false = box12112_23_gram391_left := by decide +kernel

private def box12112_23_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram391_run0 0 0 2 3 (50014266149186) true).map Grid.toRows)
private def box12112_23_gram391_right : Option (Grid 12) := box12112_23_gram391_rightRows.map Grid.ofRows
private theorem box12112_23_gram391_right_eq : splitChild? row12112Orientation.signs box12112_23_gram391_run0 0 0 2 3 (50014266149186) true = box12112_23_gram391_right := by decide +kernel

private def box12112_23_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram391_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_23_gram392_run0 : Option (Grid 12) := box12112_23_gram392_run0Rows.map Grid.ofRows
private theorem box12112_23_gram392_run0_eq : (box12112_23_gram391_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130)) = box12112_23_gram392_run0 := by decide +kernel

private theorem box12112_23_gram392_run : box12112_23_gram391_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130) = box12112_23_gram392_run0 :=
  box12112_23_gram392_run0_eq

def box12112_23_gram392 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130
private theorem box12112_23_gram392_checked : box12112_23_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram392_run (by decide +kernel)

private def box12112_23_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram391_right.bind (run row12112Orientation.signs 19 0xb172713272b1b1a5a1947283b563b263538291825182b372a1526532b1328132713251322130))).map Grid.toRows)
private def box12112_23_gram393_run0 : Option (Grid 12) := box12112_23_gram393_run0Rows.map Grid.ofRows
private theorem box12112_23_gram393_run0_eq : (box12112_23_gram391_right.bind (run row12112Orientation.signs 19 0xb172713272b1b1a5a1947283b563b263538291825182b372a1526532b1328132713251322130)) = box12112_23_gram393_run0 := by decide +kernel

private theorem box12112_23_gram393_run : box12112_23_gram391_right.bind (run row12112Orientation.signs 19 0xb172713272b1b1a5a1947283b563b263538291825182b372a1526532b1328132713251322130) = box12112_23_gram393_run0 :=
  box12112_23_gram393_run0_eq

def box12112_23_gram393 : Tree 12 := .close 19 0xb172713272b1b1a5a1947283b563b263538291825182b372a1526532b1328132713251322130
private theorem box12112_23_gram393_checked : box12112_23_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram391_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram393_run (by decide +kernel)

def box12112_23_gram391 : Tree 12 := .split 13 0xa285a8b5b873b563b372b832b263b372b263b372653272835382 2 3 (50014266149186) box12112_23_gram392 box12112_23_gram393
private theorem box12112_23_gram391_checked : box12112_23_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram390_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram391_run box12112_23_gram391_left_eq box12112_23_gram391_right_eq box12112_23_gram392_checked box12112_23_gram393_checked

private def box12112_23_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram390_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b983b873b563a18291829362b832b432b1324310a2b8b3879286a8b586b3b873b863b563b2634031b387b873b863653243814251b387549695864285b873b863658253825182b37286328132))).map Grid.toRows)
private def box12112_23_gram394_run0 : Option (Grid 12) := box12112_23_gram394_run0Rows.map Grid.ofRows
private theorem box12112_23_gram394_run0_eq : (box12112_23_gram390_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b983b873b563a18291829362b832b432b1324310a2b8b3879286a8b586b3b873b863b563b2634031b387b873b863653243814251b387549695864285b873b863658253825182b37286328132)) = box12112_23_gram394_run0 := by decide +kernel

private def box12112_23_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram394_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b194a194b983b873b563a18291829362))).map Grid.toRows)
private def box12112_23_gram394_run32 : Option (Grid 12) := box12112_23_gram394_run32Rows.map Grid.ofRows
private theorem box12112_23_gram394_run32_eq : (box12112_23_gram394_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b194a194b983b873b563a18291829362)) = box12112_23_gram394_run32 := by decide +kernel

private theorem box12112_23_gram394_run : box12112_23_gram390_right.bind (run row12112Orientation.signs 43 0x51baa1b8a8b5b194a194b983b873b563a18291829362b832b432b1324310a2b8b3879286a8b586b3b873b863b563b2634031b387b873b863653243814251b387549695864285b873b863658253825182b37286328132) = box12112_23_gram394_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b8a8b5b194a194b983b873b563a18291829362b832b432b1324310a2b8b3879286a8b586b3b873b863b563b2634031b387b873b863653243814251b387549695864285b873b863658253825182b37286328132 box12112_23_gram394_run0_eq (box12112_23_gram394_run32_eq)

def box12112_23_gram394 : Tree 12 := .close 43 0x51baa1b8a8b5b194a194b983b873b563a18291829362b832b432b1324310a2b8b3879286a8b586b3b873b863b563b2634031b387b873b863653243814251b387549695864285b873b863658253825182b37286328132
private theorem box12112_23_gram394_checked : box12112_23_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram394_run (by decide +kernel)

def box12112_23_gram390 : Tree 12 := .split 10 0xb263b372b263b372b263b372b276768386326532 2 8 (-105745263104633) box12112_23_gram391 box12112_23_gram394
private theorem box12112_23_gram390_checked : box12112_23_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram390_run box12112_23_gram390_left_eq box12112_23_gram390_right_eq box12112_23_gram391_checked box12112_23_gram394_checked

def box12112_23_gram384 : Tree 12 := .split 5 0x7283b162516261322130 3 6 (-40338589158086) box12112_23_gram385 box12112_23_gram390
private theorem box12112_23_gram384_checked : box12112_23_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram384_run box12112_23_gram384_left_eq box12112_23_gram384_right_eq box12112_23_gram385_checked box12112_23_gram390_checked

def box12112_23_gram382 : Tree 12 := .split 0 0x0 2 3 (42023451933611) box12112_23_gram383 box12112_23_gram384
private theorem box12112_23_gram382_checked : box12112_23_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram382_run box12112_23_gram382_left_eq box12112_23_gram382_right_eq box12112_23_gram383_checked box12112_23_gram384_checked

private def box12112_23_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram381_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_23_gram395_run0 : Option (Grid 12) := box12112_23_gram395_run0Rows.map Grid.ofRows
private theorem box12112_23_gram395_run0_eq : (box12112_23_gram381_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_23_gram395_run0 := by decide +kernel

private theorem box12112_23_gram395_run : box12112_23_gram381_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_23_gram395_run0 :=
  box12112_23_gram395_run0_eq

private def box12112_23_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram395_run0 0 0 2 3 (42023451933611) false).map Grid.toRows)
private def box12112_23_gram395_left : Option (Grid 12) := box12112_23_gram395_leftRows.map Grid.ofRows
private theorem box12112_23_gram395_left_eq : splitChild? row12112Orientation.signs box12112_23_gram395_run0 0 0 2 3 (42023451933611) false = box12112_23_gram395_left := by decide +kernel

private def box12112_23_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram395_run0 0 0 2 3 (42023451933611) true).map Grid.toRows)
private def box12112_23_gram395_right : Option (Grid 12) := box12112_23_gram395_rightRows.map Grid.ofRows
private theorem box12112_23_gram395_right_eq : splitChild? row12112Orientation.signs box12112_23_gram395_run0 0 0 2 3 (42023451933611) true = box12112_23_gram395_right := by decide +kernel

private def box12112_23_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram395_left.bind (run row12112Orientation.signs 12 0x32b772b67683b273b263b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_23_gram396_run0 : Option (Grid 12) := box12112_23_gram396_run0Rows.map Grid.ofRows
private theorem box12112_23_gram396_run0_eq : (box12112_23_gram395_left.bind (run row12112Orientation.signs 12 0x32b772b67683b273b263b372863263b7b276768372838632)) = box12112_23_gram396_run0 := by decide +kernel

private theorem box12112_23_gram396_run : box12112_23_gram395_left.bind (run row12112Orientation.signs 12 0x32b772b67683b273b263b372863263b7b276768372838632) = box12112_23_gram396_run0 :=
  box12112_23_gram396_run0_eq

def box12112_23_gram396 : Tree 12 := .close 12 0x32b772b67683b273b263b372863263b7b276768372838632
private theorem box12112_23_gram396_checked : box12112_23_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram396_run (by decide +kernel)

private def box12112_23_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram395_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_23_gram397_run0 : Option (Grid 12) := box12112_23_gram397_run0Rows.map Grid.ofRows
private theorem box12112_23_gram397_run0_eq : (box12112_23_gram395_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_23_gram397_run0 := by decide +kernel

private theorem box12112_23_gram397_run : box12112_23_gram395_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_23_gram397_run0 :=
  box12112_23_gram397_run0_eq

def box12112_23_gram397 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_23_gram397_checked : box12112_23_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram397_run (by decide +kernel)

def box12112_23_gram395 : Tree 12 := .split 3 0x863242858652 2 3 (42023451933611) box12112_23_gram396 box12112_23_gram397
private theorem box12112_23_gram395_checked : box12112_23_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram395_run box12112_23_gram395_left_eq box12112_23_gram395_right_eq box12112_23_gram396_checked box12112_23_gram397_checked

def box12112_23_gram381 : Tree 12 := .split 3 0x865265326130 2 8 (-94359057447180) box12112_23_gram382 box12112_23_gram395
private theorem box12112_23_gram381_checked : box12112_23_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram381_run box12112_23_gram381_left_eq box12112_23_gram381_right_eq box12112_23_gram382_checked box12112_23_gram395_checked

def box12112_23_gram365 : Tree 12 := .split 3 0x865265326032 3 6 (-52174765499981) box12112_23_gram366 box12112_23_gram381
theorem box12112_23_gram365_checked : box12112_23_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram365_run box12112_23_gram365_left_eq box12112_23_gram365_right_eq box12112_23_gram366_checked box12112_23_gram381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
