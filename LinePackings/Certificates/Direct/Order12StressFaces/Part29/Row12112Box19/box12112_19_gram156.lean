module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_19_gram156_run : box12112_19_gram155_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram155_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram155_left

private def box12112_19_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram155_left 0 0 3 6 (-6617968113910) false).map Grid.toRows)
private def box12112_19_gram156_left : Option (Grid 12) := box12112_19_gram156_leftRows.map Grid.ofRows
private theorem box12112_19_gram156_left_eq : splitChild? row12112Orientation.signs box12112_19_gram155_left 0 0 3 6 (-6617968113910) false = box12112_19_gram156_left := by decide +kernel

private def box12112_19_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram155_left 0 0 3 6 (-6617968113910) true).map Grid.toRows)
private def box12112_19_gram156_right : Option (Grid 12) := box12112_19_gram156_rightRows.map Grid.ofRows
private theorem box12112_19_gram156_right_eq : splitChild? row12112Orientation.signs box12112_19_gram155_left 0 0 3 6 (-6617968113910) true = box12112_19_gram156_right := by decide +kernel

private theorem box12112_19_gram157_run : box12112_19_gram156_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram156_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram156_left

private def box12112_19_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram156_left 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram157_left : Option (Grid 12) := box12112_19_gram157_leftRows.map Grid.ofRows
private theorem box12112_19_gram157_left_eq : splitChild? row12112Orientation.signs box12112_19_gram156_left 0 0 2 3 (47601019977216) false = box12112_19_gram157_left := by decide +kernel

private def box12112_19_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram156_left 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram157_right : Option (Grid 12) := box12112_19_gram157_rightRows.map Grid.ofRows
private theorem box12112_19_gram157_right_eq : splitChild? row12112Orientation.signs box12112_19_gram156_left 0 0 2 3 (47601019977216) true = box12112_19_gram157_right := by decide +kernel

private theorem box12112_19_gram158_run : box12112_19_gram157_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram157_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram157_left

private def box12112_19_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram157_left 0 0 2 8 (-184480615712391) false).map Grid.toRows)
private def box12112_19_gram158_left : Option (Grid 12) := box12112_19_gram158_leftRows.map Grid.ofRows
private theorem box12112_19_gram158_left_eq : splitChild? row12112Orientation.signs box12112_19_gram157_left 0 0 2 8 (-184480615712391) false = box12112_19_gram158_left := by decide +kernel

private def box12112_19_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram157_left 0 0 2 8 (-184480615712391) true).map Grid.toRows)
private def box12112_19_gram158_right : Option (Grid 12) := box12112_19_gram158_rightRows.map Grid.ofRows
private theorem box12112_19_gram158_right_eq : splitChild? row12112Orientation.signs box12112_19_gram157_left 0 0 2 8 (-184480615712391) true = box12112_19_gram158_right := by decide +kernel

private def box12112_19_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram158_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram159_run0 : Option (Grid 12) := box12112_19_gram159_run0Rows.map Grid.ofRows
private theorem box12112_19_gram159_run0_eq : (box12112_19_gram158_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram159_run0 := by decide +kernel

private theorem box12112_19_gram159_run : box12112_19_gram158_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram159_run0 :=
  box12112_19_gram159_run0_eq

def box12112_19_gram159 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram159_checked : box12112_19_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram158_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram159_run (by decide +kernel)

private theorem box12112_19_gram160_run : box12112_19_gram158_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram158_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram158_right

private def box12112_19_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram158_right 0 0 3 6 (-18512424242896) false).map Grid.toRows)
private def box12112_19_gram160_left : Option (Grid 12) := box12112_19_gram160_leftRows.map Grid.ofRows
private theorem box12112_19_gram160_left_eq : splitChild? row12112Orientation.signs box12112_19_gram158_right 0 0 3 6 (-18512424242896) false = box12112_19_gram160_left := by decide +kernel

private def box12112_19_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram158_right 0 0 3 6 (-18512424242896) true).map Grid.toRows)
private def box12112_19_gram160_right : Option (Grid 12) := box12112_19_gram160_rightRows.map Grid.ofRows
private theorem box12112_19_gram160_right_eq : splitChild? row12112Orientation.signs box12112_19_gram158_right 0 0 3 6 (-18512424242896) true = box12112_19_gram160_right := by decide +kernel

private def box12112_19_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram160_left.bind (run row12112Orientation.signs 5 0x93659582768386326532))).map Grid.toRows)
private def box12112_19_gram161_run0 : Option (Grid 12) := box12112_19_gram161_run0Rows.map Grid.ofRows
private theorem box12112_19_gram161_run0_eq : (box12112_19_gram160_left.bind (run row12112Orientation.signs 5 0x93659582768386326532)) = box12112_19_gram161_run0 := by decide +kernel

private theorem box12112_19_gram161_run : box12112_19_gram160_left.bind (run row12112Orientation.signs 5 0x93659582768386326532) = box12112_19_gram161_run0 :=
  box12112_19_gram161_run0_eq

private def box12112_19_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram161_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram161_left : Option (Grid 12) := box12112_19_gram161_leftRows.map Grid.ofRows
private theorem box12112_19_gram161_left_eq : splitChild? row12112Orientation.signs box12112_19_gram161_run0 0 0 2 3 (35731170198992) false = box12112_19_gram161_left := by decide +kernel

private def box12112_19_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram161_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram161_right : Option (Grid 12) := box12112_19_gram161_rightRows.map Grid.ofRows
private theorem box12112_19_gram161_right_eq : splitChild? row12112Orientation.signs box12112_19_gram161_run0 0 0 2 3 (35731170198992) true = box12112_19_gram161_right := by decide +kernel

private def box12112_19_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram161_left.bind (run row12112Orientation.signs 3 0x728375632130))).map Grid.toRows)
private def box12112_19_gram162_run0 : Option (Grid 12) := box12112_19_gram162_run0Rows.map Grid.ofRows
private theorem box12112_19_gram162_run0_eq : (box12112_19_gram161_left.bind (run row12112Orientation.signs 3 0x728375632130)) = box12112_19_gram162_run0 := by decide +kernel

private theorem box12112_19_gram162_run : box12112_19_gram161_left.bind (run row12112Orientation.signs 3 0x728375632130) = box12112_19_gram162_run0 :=
  box12112_19_gram162_run0_eq

private def box12112_19_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram162_run0 0 0 2 8 (-173028813736732) false).map Grid.toRows)
private def box12112_19_gram162_left : Option (Grid 12) := box12112_19_gram162_leftRows.map Grid.ofRows
private theorem box12112_19_gram162_left_eq : splitChild? row12112Orientation.signs box12112_19_gram162_run0 0 0 2 8 (-173028813736732) false = box12112_19_gram162_left := by decide +kernel

private def box12112_19_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram162_run0 0 0 2 8 (-173028813736732) true).map Grid.toRows)
private def box12112_19_gram162_right : Option (Grid 12) := box12112_19_gram162_rightRows.map Grid.ofRows
private theorem box12112_19_gram162_right_eq : splitChild? row12112Orientation.signs box12112_19_gram162_run0 0 0 2 8 (-173028813736732) true = box12112_19_gram162_right := by decide +kernel

private def box12112_19_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram162_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram163_run0 : Option (Grid 12) := box12112_19_gram163_run0Rows.map Grid.ofRows
private theorem box12112_19_gram163_run0_eq : (box12112_19_gram162_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram163_run0 := by decide +kernel

private theorem box12112_19_gram163_run : box12112_19_gram162_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram163_run0 :=
  box12112_19_gram163_run0_eq

def box12112_19_gram163 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram163_checked : box12112_19_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram162_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram163_run (by decide +kernel)

private def box12112_19_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram162_right.bind (run row12112Orientation.signs 7 0x917271329286a285728550828652))).map Grid.toRows)
private def box12112_19_gram164_run0 : Option (Grid 12) := box12112_19_gram164_run0Rows.map Grid.ofRows
private theorem box12112_19_gram164_run0_eq : (box12112_19_gram162_right.bind (run row12112Orientation.signs 7 0x917271329286a285728550828652)) = box12112_19_gram164_run0 := by decide +kernel

private theorem box12112_19_gram164_run : box12112_19_gram162_right.bind (run row12112Orientation.signs 7 0x917271329286a285728550828652) = box12112_19_gram164_run0 :=
  box12112_19_gram164_run0_eq

private def box12112_19_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram164_run0 0 0 3 6 (-24459652307389) false).map Grid.toRows)
private def box12112_19_gram164_left : Option (Grid 12) := box12112_19_gram164_leftRows.map Grid.ofRows
private theorem box12112_19_gram164_left_eq : splitChild? row12112Orientation.signs box12112_19_gram164_run0 0 0 3 6 (-24459652307389) false = box12112_19_gram164_left := by decide +kernel

private def box12112_19_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram164_run0 0 0 3 6 (-24459652307389) true).map Grid.toRows)
private def box12112_19_gram164_right : Option (Grid 12) := box12112_19_gram164_rightRows.map Grid.ofRows
private theorem box12112_19_gram164_right_eq : splitChild? row12112Orientation.signs box12112_19_gram164_run0 0 0 3 6 (-24459652307389) true = box12112_19_gram164_right := by decide +kernel

private def box12112_19_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram164_left.bind (run row12112Orientation.signs 6 0x6197a1949176768386326132))).map Grid.toRows)
private def box12112_19_gram165_run0 : Option (Grid 12) := box12112_19_gram165_run0Rows.map Grid.ofRows
private theorem box12112_19_gram165_run0_eq : (box12112_19_gram164_left.bind (run row12112Orientation.signs 6 0x6197a1949176768386326132)) = box12112_19_gram165_run0 := by decide +kernel

private theorem box12112_19_gram165_run : box12112_19_gram164_left.bind (run row12112Orientation.signs 6 0x6197a1949176768386326132) = box12112_19_gram165_run0 :=
  box12112_19_gram165_run0_eq

private def box12112_19_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram165_run0 0 0 2 3 (29796245309880) false).map Grid.toRows)
private def box12112_19_gram165_left : Option (Grid 12) := box12112_19_gram165_leftRows.map Grid.ofRows
private theorem box12112_19_gram165_left_eq : splitChild? row12112Orientation.signs box12112_19_gram165_run0 0 0 2 3 (29796245309880) false = box12112_19_gram165_left := by decide +kernel

private def box12112_19_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram165_run0 0 0 2 3 (29796245309880) true).map Grid.toRows)
private def box12112_19_gram165_right : Option (Grid 12) := box12112_19_gram165_rightRows.map Grid.ofRows
private theorem box12112_19_gram165_right_eq : splitChild? row12112Orientation.signs box12112_19_gram165_run0 0 0 2 3 (29796245309880) true = box12112_19_gram165_right := by decide +kernel

private def box12112_19_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram165_left.bind (run row12112Orientation.signs 32 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b3769783763271324081907140314398728593659065756381639582b372a17270328491927190716197928691767283816386527632653271326132803260322130))).map Grid.toRows)
private def box12112_19_gram166_run0 : Option (Grid 12) := box12112_19_gram166_run0Rows.map Grid.ofRows
private theorem box12112_19_gram166_run0_eq : (box12112_19_gram165_left.bind (run row12112Orientation.signs 32 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b3769783763271324081907140314398728593659065756381639582b372a17270328491927190716197928691767283816386527632653271326132803260322130)) = box12112_19_gram166_run0 := by decide +kernel

private def box12112_19_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram166_run0.bind (run row12112Orientation.signs 22 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b376))).map Grid.toRows)
private def box12112_19_gram166_run32 : Option (Grid 12) := box12112_19_gram166_run32Rows.map Grid.ofRows
private theorem box12112_19_gram166_run32_eq : (box12112_19_gram166_run0.bind (run row12112Orientation.signs 22 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b376)) = box12112_19_gram166_run32 := by decide +kernel

private theorem box12112_19_gram166_run : box12112_19_gram165_left.bind (run row12112Orientation.signs 54 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b3769783763271324081907140314398728593659065756381639582b372a17270328491927190716197928691767283816386527632653271326132803260322130) = box12112_19_gram166_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b3769783763271324081907140314398728593659065756381639582b372a17270328491927190716197928691767283816386527632653271326132803260322130 box12112_19_gram166_run0_eq (box12112_19_gram166_run32_eq)

def box12112_19_gram166 : Tree 12 := .close 54 0xa253a243a372a3424231a72143214263a253a34143214398a3b7426364814361a7218490431042106197b3769783763271324081907140314398728593659065756381639582b372a17270328491927190716197928691767283816386527632653271326132803260322130
private theorem box12112_19_gram166_checked : box12112_19_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram166_run (by decide +kernel)

private def box12112_19_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram165_right.bind (run row12112Orientation.signs 5 0x71967683863261322130))).map Grid.toRows)
private def box12112_19_gram167_run0 : Option (Grid 12) := box12112_19_gram167_run0Rows.map Grid.ofRows
private theorem box12112_19_gram167_run0_eq : (box12112_19_gram165_right.bind (run row12112Orientation.signs 5 0x71967683863261322130)) = box12112_19_gram167_run0 := by decide +kernel

private theorem box12112_19_gram167_run : box12112_19_gram165_right.bind (run row12112Orientation.signs 5 0x71967683863261322130) = box12112_19_gram167_run0 :=
  box12112_19_gram167_run0_eq

def box12112_19_gram167 : Tree 12 := .close 5 0x71967683863261322130
private theorem box12112_19_gram167_checked : box12112_19_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram167_run (by decide +kernel)

def box12112_19_gram165 : Tree 12 := .split 6 0x6197a1949176768386326132 2 3 (29796245309880) box12112_19_gram166 box12112_19_gram167
private theorem box12112_19_gram165_checked : box12112_19_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram164_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram165_run box12112_19_gram165_left_eq box12112_19_gram165_right_eq box12112_19_gram166_checked box12112_19_gram167_checked

private def box12112_19_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram164_right.bind (run row12112Orientation.signs 7 0xb263b37676327285756376836532))).map Grid.toRows)
private def box12112_19_gram168_run0 : Option (Grid 12) := box12112_19_gram168_run0Rows.map Grid.ofRows
private theorem box12112_19_gram168_run0_eq : (box12112_19_gram164_right.bind (run row12112Orientation.signs 7 0xb263b37676327285756376836532)) = box12112_19_gram168_run0 := by decide +kernel

private theorem box12112_19_gram168_run : box12112_19_gram164_right.bind (run row12112Orientation.signs 7 0xb263b37676327285756376836532) = box12112_19_gram168_run0 :=
  box12112_19_gram168_run0_eq

private def box12112_19_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram168_run0 0 0 2 3 (29796245309880) false).map Grid.toRows)
private def box12112_19_gram168_left : Option (Grid 12) := box12112_19_gram168_leftRows.map Grid.ofRows
private theorem box12112_19_gram168_left_eq : splitChild? row12112Orientation.signs box12112_19_gram168_run0 0 0 2 3 (29796245309880) false = box12112_19_gram168_left := by decide +kernel

private def box12112_19_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram168_run0 0 0 2 3 (29796245309880) true).map Grid.toRows)
private def box12112_19_gram168_right : Option (Grid 12) := box12112_19_gram168_rightRows.map Grid.ofRows
private theorem box12112_19_gram168_right_eq : splitChild? row12112Orientation.signs box12112_19_gram168_run0 0 0 2 3 (29796245309880) true = box12112_19_gram168_right := by decide +kernel

private def box12112_19_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram168_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b372763271327032927172859365a1947563b2639582b3727632653292869176728572837563b2635382b372506286528632763265327132613251328032603292712130))).map Grid.toRows)
private def box12112_19_gram169_run0 : Option (Grid 12) := box12112_19_gram169_run0Rows.map Grid.ofRows
private theorem box12112_19_gram169_run0_eq : (box12112_19_gram168_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b372763271327032927172859365a1947563b2639582b3727632653292869176728572837563b2635382b372506286528632763265327132613251328032603292712130)) = box12112_19_gram169_run0 := by decide +kernel

private def box12112_19_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram169_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b3727632))).map Grid.toRows)
private def box12112_19_gram169_run32 : Option (Grid 12) := box12112_19_gram169_run32Rows.map Grid.ofRows
private theorem box12112_19_gram169_run32_eq : (box12112_19_gram169_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b3727632)) = box12112_19_gram169_run32 := by decide +kernel

private def box12112_19_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram169_run32.bind (run row12112Orientation.signs 9 0x51baa1b7b1a5a194a941a721a15051baa0b8))).map Grid.toRows)
private def box12112_19_gram169_run64 : Option (Grid 12) := box12112_19_gram169_run64Rows.map Grid.ofRows
private theorem box12112_19_gram169_run64_eq : (box12112_19_gram169_run32.bind (run row12112Orientation.signs 9 0x51baa1b7b1a5a194a941a721a15051baa0b8)) = box12112_19_gram169_run64 := by decide +kernel

private theorem box12112_19_gram169_run : box12112_19_gram168_left.bind (run row12112Orientation.signs 73 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b372763271327032927172859365a1947563b2639582b3727632653292869176728572837563b2635382b372506286528632763265327132613251328032603292712130) = box12112_19_gram169_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b372763271327032927172859365a1947563b2639582b3727632653292869176728572837563b2635382b372506286528632763265327132613251328032603292712130 box12112_19_gram169_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b3727632 box12112_19_gram169_run32_eq (box12112_19_gram169_run64_eq))

def box12112_19_gram169 : Tree 12 := .close 73 0x51baa1b7b1a5a194a941a721a15051baa0b8a0b7a8b5b1a5a2859183b863b56381635163b063b372a172b132b032a051a7216197a8b593659783b863b563b26351639582b372b263b163b372b263b372763271327032927172859365a1947563b2639582b3727632653292869176728572837563b2635382b372506286528632763265327132613251328032603292712130
private theorem box12112_19_gram169_checked : box12112_19_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram169_run (by decide +kernel)

private def box12112_19_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram168_right.bind (run row12112Orientation.signs 6 0x619776839172863261322130))).map Grid.toRows)
private def box12112_19_gram170_run0 : Option (Grid 12) := box12112_19_gram170_run0Rows.map Grid.ofRows
private theorem box12112_19_gram170_run0_eq : (box12112_19_gram168_right.bind (run row12112Orientation.signs 6 0x619776839172863261322130)) = box12112_19_gram170_run0 := by decide +kernel

private theorem box12112_19_gram170_run : box12112_19_gram168_right.bind (run row12112Orientation.signs 6 0x619776839172863261322130) = box12112_19_gram170_run0 :=
  box12112_19_gram170_run0_eq

def box12112_19_gram170 : Tree 12 := .close 6 0x619776839172863261322130
private theorem box12112_19_gram170_checked : box12112_19_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram170_run (by decide +kernel)

def box12112_19_gram168 : Tree 12 := .split 7 0xb263b37676327285756376836532 2 3 (29796245309880) box12112_19_gram169 box12112_19_gram170
private theorem box12112_19_gram168_checked : box12112_19_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram164_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram168_run box12112_19_gram168_left_eq box12112_19_gram168_right_eq box12112_19_gram169_checked box12112_19_gram170_checked

def box12112_19_gram164 : Tree 12 := .split 7 0x917271329286a285728550828652 3 6 (-24459652307389) box12112_19_gram165 box12112_19_gram168
private theorem box12112_19_gram164_checked : box12112_19_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram164_run box12112_19_gram164_left_eq box12112_19_gram164_right_eq box12112_19_gram165_checked box12112_19_gram168_checked

def box12112_19_gram162 : Tree 12 := .split 3 0x728375632130 2 8 (-173028813736732) box12112_19_gram163 box12112_19_gram164
private theorem box12112_19_gram162_checked : box12112_19_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram162_run box12112_19_gram162_left_eq box12112_19_gram162_right_eq box12112_19_gram163_checked box12112_19_gram164_checked

private def box12112_19_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram161_right.bind (run row12112Orientation.signs 8 0x71969176768391838632813261322130))).map Grid.toRows)
private def box12112_19_gram171_run0 : Option (Grid 12) := box12112_19_gram171_run0Rows.map Grid.ofRows
private theorem box12112_19_gram171_run0_eq : (box12112_19_gram161_right.bind (run row12112Orientation.signs 8 0x71969176768391838632813261322130)) = box12112_19_gram171_run0 := by decide +kernel

private theorem box12112_19_gram171_run : box12112_19_gram161_right.bind (run row12112Orientation.signs 8 0x71969176768391838632813261322130) = box12112_19_gram171_run0 :=
  box12112_19_gram171_run0_eq

def box12112_19_gram171 : Tree 12 := .close 8 0x71969176768391838632813261322130
private theorem box12112_19_gram171_checked : box12112_19_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram171_run (by decide +kernel)

def box12112_19_gram161 : Tree 12 := .split 5 0x93659582768386326532 2 3 (35731170198992) box12112_19_gram162 box12112_19_gram171
private theorem box12112_19_gram161_checked : box12112_19_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram160_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram161_run box12112_19_gram161_left_eq box12112_19_gram161_right_eq box12112_19_gram162_checked box12112_19_gram171_checked

private def box12112_19_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram160_right.bind (run row12112Orientation.signs 1 0x9285))).map Grid.toRows)
private def box12112_19_gram172_run0 : Option (Grid 12) := box12112_19_gram172_run0Rows.map Grid.ofRows
private theorem box12112_19_gram172_run0_eq : (box12112_19_gram160_right.bind (run row12112Orientation.signs 1 0x9285)) = box12112_19_gram172_run0 := by decide +kernel

private theorem box12112_19_gram172_run : box12112_19_gram160_right.bind (run row12112Orientation.signs 1 0x9285) = box12112_19_gram172_run0 :=
  box12112_19_gram172_run0_eq

private def box12112_19_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram172_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram172_left : Option (Grid 12) := box12112_19_gram172_leftRows.map Grid.ofRows
private theorem box12112_19_gram172_left_eq : splitChild? row12112Orientation.signs box12112_19_gram172_run0 0 0 2 3 (35731170198992) false = box12112_19_gram172_left := by decide +kernel

private def box12112_19_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram172_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram172_right : Option (Grid 12) := box12112_19_gram172_rightRows.map Grid.ofRows
private theorem box12112_19_gram172_right_eq : splitChild? row12112Orientation.signs box12112_19_gram172_run0 0 0 2 3 (35731170198992) true = box12112_19_gram172_right := by decide +kernel

private def box12112_19_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram172_left.bind (run row12112Orientation.signs 4 0x7283863251322130))).map Grid.toRows)
private def box12112_19_gram173_run0 : Option (Grid 12) := box12112_19_gram173_run0Rows.map Grid.ofRows
private theorem box12112_19_gram173_run0_eq : (box12112_19_gram172_left.bind (run row12112Orientation.signs 4 0x7283863251322130)) = box12112_19_gram173_run0 := by decide +kernel

private theorem box12112_19_gram173_run : box12112_19_gram172_left.bind (run row12112Orientation.signs 4 0x7283863251322130) = box12112_19_gram173_run0 :=
  box12112_19_gram173_run0_eq

private def box12112_19_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram173_run0 0 0 2 8 (-173028813736732) false).map Grid.toRows)
private def box12112_19_gram173_left : Option (Grid 12) := box12112_19_gram173_leftRows.map Grid.ofRows
private theorem box12112_19_gram173_left_eq : splitChild? row12112Orientation.signs box12112_19_gram173_run0 0 0 2 8 (-173028813736732) false = box12112_19_gram173_left := by decide +kernel

private def box12112_19_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram173_run0 0 0 2 8 (-173028813736732) true).map Grid.toRows)
private def box12112_19_gram173_right : Option (Grid 12) := box12112_19_gram173_rightRows.map Grid.ofRows
private theorem box12112_19_gram173_right_eq : splitChild? row12112Orientation.signs box12112_19_gram173_run0 0 0 2 8 (-173028813736732) true = box12112_19_gram173_right := by decide +kernel

private def box12112_19_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram173_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram174_run0 : Option (Grid 12) := box12112_19_gram174_run0Rows.map Grid.ofRows
private theorem box12112_19_gram174_run0_eq : (box12112_19_gram173_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram174_run0 := by decide +kernel

private theorem box12112_19_gram174_run : box12112_19_gram173_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram174_run0 :=
  box12112_19_gram174_run0_eq

def box12112_19_gram174 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram174_checked : box12112_19_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram174_run (by decide +kernel)

private def box12112_19_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram173_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_19_gram175_run0 : Option (Grid 12) := box12112_19_gram175_run0Rows.map Grid.ofRows
private theorem box12112_19_gram175_run0_eq : (box12112_19_gram173_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_19_gram175_run0 := by decide +kernel

private theorem box12112_19_gram175_run : box12112_19_gram173_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_19_gram175_run0 :=
  box12112_19_gram175_run0_eq

private def box12112_19_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram175_run0 0 0 3 6 (-12565196178403) false).map Grid.toRows)
private def box12112_19_gram175_left : Option (Grid 12) := box12112_19_gram175_leftRows.map Grid.ofRows
private theorem box12112_19_gram175_left_eq : splitChild? row12112Orientation.signs box12112_19_gram175_run0 0 0 3 6 (-12565196178403) false = box12112_19_gram175_left := by decide +kernel

private def box12112_19_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram175_run0 0 0 3 6 (-12565196178403) true).map Grid.toRows)
private def box12112_19_gram175_right : Option (Grid 12) := box12112_19_gram175_rightRows.map Grid.ofRows
private theorem box12112_19_gram175_right_eq : splitChild? row12112Orientation.signs box12112_19_gram175_run0 0 0 3 6 (-12565196178403) true = box12112_19_gram175_right := by decide +kernel

private def box12112_19_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram175_left.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729365b263958292719286b3767285b165867375637632713272857683756351638632763265326132))).map Grid.toRows)
private def box12112_19_gram176_run0 : Option (Grid 12) := box12112_19_gram176_run0Rows.map Grid.ofRows
private theorem box12112_19_gram176_run0_eq : (box12112_19_gram175_left.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729365b263958292719286b3767285b165867375637632713272857683756351638632763265326132)) = box12112_19_gram176_run0 := by decide +kernel

private def box12112_19_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram176_run0.bind (run row12112Orientation.signs 7 0xa8b5b863b563b263b372b263b372))).map Grid.toRows)
private def box12112_19_gram176_run32 : Option (Grid 12) := box12112_19_gram176_run32Rows.map Grid.ofRows
private theorem box12112_19_gram176_run32_eq : (box12112_19_gram176_run0.bind (run row12112Orientation.signs 7 0xa8b5b863b563b263b372b263b372)) = box12112_19_gram176_run32 := by decide +kernel

private theorem box12112_19_gram176_run : box12112_19_gram175_left.bind (run row12112Orientation.signs 39 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729365b263958292719286b3767285b165867375637632713272857683756351638632763265326132) = box12112_19_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729365b263958292719286b3767285b165867375637632713272857683756351638632763265326132 box12112_19_gram176_run0_eq (box12112_19_gram176_run32_eq)

private def box12112_19_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram176_run32 0 0 2 3 (29796245309880) false).map Grid.toRows)
private def box12112_19_gram176_left : Option (Grid 12) := box12112_19_gram176_leftRows.map Grid.ofRows
private theorem box12112_19_gram176_left_eq : splitChild? row12112Orientation.signs box12112_19_gram176_run32 0 0 2 3 (29796245309880) false = box12112_19_gram176_left := by decide +kernel

private def box12112_19_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram176_run32 0 0 2 3 (29796245309880) true).map Grid.toRows)
private def box12112_19_gram176_right : Option (Grid 12) := box12112_19_gram176_rightRows.map Grid.ofRows
private theorem box12112_19_gram176_right_eq : splitChild? row12112Orientation.signs box12112_19_gram176_run32 0 0 2 3 (29796245309880) true = box12112_19_gram176_right := by decide +kernel

private def box12112_19_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram176_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563b2635163b0637063b372a17291726532b1327132a051a7219286a2857285a194728391837563b263816351635382b37250628652863265326132803260322130))).map Grid.toRows)
private def box12112_19_gram177_run0 : Option (Grid 12) := box12112_19_gram177_run0Rows.map Grid.ofRows
private theorem box12112_19_gram177_run0_eq : (box12112_19_gram176_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563b2635163b0637063b372a17291726532b1327132a051a7219286a2857285a194728391837563b263816351635382b37250628652863265326132803260322130)) = box12112_19_gram177_run0 := by decide +kernel

private def box12112_19_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram177_run0.bind (run row12112Orientation.signs 21 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563))).map Grid.toRows)
private def box12112_19_gram177_run32 : Option (Grid 12) := box12112_19_gram177_run32Rows.map Grid.ofRows
private theorem box12112_19_gram177_run32_eq : (box12112_19_gram177_run0.bind (run row12112Orientation.signs 21 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563)) = box12112_19_gram177_run32 := by decide +kernel

private theorem box12112_19_gram177_run : box12112_19_gram176_left.bind (run row12112Orientation.signs 53 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563b2635163b0637063b372a17291726532b1327132a051a7219286a2857285a194728391837563b263816351635382b37250628652863265326132803260322130) = box12112_19_gram177_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563b2635163b0637063b372a17291726532b1327132a051a7219286a2857285a194728391837563b263816351635382b37250628652863265326132803260322130 box12112_19_gram177_run0_eq (box12112_19_gram177_run32_eq)

def box12112_19_gram177 : Tree 12 := .close 53 0x21a3a163a653a253a3b2b372a352a2b1a251a321a150a31051baa0b8a3b7a0b7a8b5b1a5a194b863b563b2635163b0637063b372a17291726532b1327132a051a7219286a2857285a194728391837563b263816351635382b37250628652863265326132803260322130
private theorem box12112_19_gram177_checked : box12112_19_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram177_run (by decide +kernel)

private def box12112_19_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram176_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130))).map Grid.toRows)
private def box12112_19_gram178_run0 : Option (Grid 12) := box12112_19_gram178_run0Rows.map Grid.ofRows
private theorem box12112_19_gram178_run0_eq : (box12112_19_gram176_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130)) = box12112_19_gram178_run0 := by decide +kernel

private theorem box12112_19_gram178_run : box12112_19_gram176_right.bind (run row12112Orientation.signs 7 0x6198819691838632813261322130) = box12112_19_gram178_run0 :=
  box12112_19_gram178_run0_eq

def box12112_19_gram178 : Tree 12 := .close 7 0x6198819691838632813261322130
private theorem box12112_19_gram178_checked : box12112_19_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram178_run (by decide +kernel)

def box12112_19_gram176 : Tree 12 := .split 39 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729365b263958292719286b3767285b165867375637632713272857683756351638632763265326132 2 3 (29796245309880) box12112_19_gram177 box12112_19_gram178
private theorem box12112_19_gram176_checked : box12112_19_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram176_run box12112_19_gram176_left_eq box12112_19_gram176_right_eq box12112_19_gram177_checked box12112_19_gram178_checked

private def box12112_19_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram175_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729286728586737563b263a0527632b3767285b165768375635163506286527632653261326032))).map Grid.toRows)
private def box12112_19_gram179_run0 : Option (Grid 12) := box12112_19_gram179_run0Rows.map Grid.ofRows
private theorem box12112_19_gram179_run0_eq : (box12112_19_gram175_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729286728586737563b263a0527632b3767285b165768375635163506286527632653261326032)) = box12112_19_gram179_run0 := by decide +kernel

private def box12112_19_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram179_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_19_gram179_run32 : Option (Grid 12) := box12112_19_gram179_run32Rows.map Grid.ofRows
private theorem box12112_19_gram179_run32_eq : (box12112_19_gram179_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_19_gram179_run32 := by decide +kernel

private theorem box12112_19_gram179_run : box12112_19_gram175_right.bind (run row12112Orientation.signs 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729286728586737563b263a0527632b3767285b165768375635163506286527632653261326032) = box12112_19_gram179_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729286728586737563b263a0527632b3767285b165768375635163506286527632653261326032 box12112_19_gram179_run0_eq (box12112_19_gram179_run32_eq)

private def box12112_19_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram179_run32 0 0 2 3 (29796245309880) false).map Grid.toRows)
private def box12112_19_gram179_left : Option (Grid 12) := box12112_19_gram179_leftRows.map Grid.ofRows
private theorem box12112_19_gram179_left_eq : splitChild? row12112Orientation.signs box12112_19_gram179_run32 0 0 2 3 (29796245309880) false = box12112_19_gram179_left := by decide +kernel

private def box12112_19_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram179_run32 0 0 2 3 (29796245309880) true).map Grid.toRows)
private def box12112_19_gram179_right : Option (Grid 12) := box12112_19_gram179_rightRows.map Grid.ofRows
private theorem box12112_19_gram179_right_eq : splitChild? row12112Orientation.signs box12112_19_gram179_run32 0 0 2 3 (29796245309880) true = box12112_19_gram179_right := by decide +kernel

private def box12112_19_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram179_left.bind (run row12112Orientation.signs 32 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063b37291726532b1327132a051a150a0b89286a8b57285a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132b032803260322130))).map Grid.toRows)
private def box12112_19_gram180_run0 : Option (Grid 12) := box12112_19_gram180_run0Rows.map Grid.ofRows
private theorem box12112_19_gram180_run0_eq : (box12112_19_gram179_left.bind (run row12112Orientation.signs 32 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063b37291726532b1327132a051a150a0b89286a8b57285a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132b032803260322130)) = box12112_19_gram180_run0 := by decide +kernel

private def box12112_19_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram180_run0.bind (run row12112Orientation.signs 20 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063))).map Grid.toRows)
private def box12112_19_gram180_run32 : Option (Grid 12) := box12112_19_gram180_run32Rows.map Grid.ofRows
private theorem box12112_19_gram180_run32_eq : (box12112_19_gram180_run0.bind (run row12112Orientation.signs 20 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063)) = box12112_19_gram180_run32 := by decide +kernel

private theorem box12112_19_gram180_run : box12112_19_gram179_left.bind (run row12112Orientation.signs 52 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063b37291726532b1327132a051a150a0b89286a8b57285a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132b032803260322130) = box12112_19_gram180_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063b37291726532b1327132a051a150a0b89286a8b57285a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132b032803260322130 box12112_19_gram180_run0_eq (box12112_19_gram180_run32_eq)

def box12112_19_gram180 : Tree 12 := .close 52 0x10a3a3b2a352a2b1a251a051a321a150a31051baa0b8a3b7a8b5b1a5a285a194b863b5635163b063b37291726532b1327132a051a150a0b89286a8b57285a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132b032803260322130
private theorem box12112_19_gram180_checked : box12112_19_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram180_run (by decide +kernel)

private def box12112_19_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram179_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5635163538291726532b132613251322130))).map Grid.toRows)
private def box12112_19_gram181_run0 : Option (Grid 12) := box12112_19_gram181_run0Rows.map Grid.ofRows
private theorem box12112_19_gram181_run0_eq : (box12112_19_gram179_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5635163538291726532b132613251322130)) = box12112_19_gram181_run0 := by decide +kernel

private theorem box12112_19_gram181_run : box12112_19_gram179_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5635163538291726532b132613251322130) = box12112_19_gram181_run0 :=
  box12112_19_gram181_run0_eq

def box12112_19_gram181 : Tree 12 := .close 11 0xb1a5a194b5635163538291726532b132613251322130
private theorem box12112_19_gram181_checked : box12112_19_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram181_run (by decide +kernel)

def box12112_19_gram179 : Tree 12 := .split 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729286728586737563b263a0527632b3767285b165768375635163506286527632653261326032 2 3 (29796245309880) box12112_19_gram180 box12112_19_gram181
private theorem box12112_19_gram179_checked : box12112_19_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram179_run box12112_19_gram179_left_eq box12112_19_gram179_right_eq box12112_19_gram180_checked box12112_19_gram181_checked

def box12112_19_gram175 : Tree 12 := .split 1 0x5082 3 6 (-12565196178403) box12112_19_gram176 box12112_19_gram179
private theorem box12112_19_gram175_checked : box12112_19_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram175_run box12112_19_gram175_left_eq box12112_19_gram175_right_eq box12112_19_gram176_checked box12112_19_gram179_checked

def box12112_19_gram173 : Tree 12 := .split 4 0x7283863251322130 2 8 (-173028813736732) box12112_19_gram174 box12112_19_gram175
private theorem box12112_19_gram173_checked : box12112_19_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram173_run box12112_19_gram173_left_eq box12112_19_gram173_right_eq box12112_19_gram174_checked box12112_19_gram175_checked

private def box12112_19_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram172_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130))).map Grid.toRows)
private def box12112_19_gram182_run0 : Option (Grid 12) := box12112_19_gram182_run0Rows.map Grid.ofRows
private theorem box12112_19_gram182_run0_eq : (box12112_19_gram172_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130)) = box12112_19_gram182_run0 := by decide +kernel

private theorem box12112_19_gram182_run : box12112_19_gram172_right.bind (run row12112Orientation.signs 8 0x71967683918393628632813261322130) = box12112_19_gram182_run0 :=
  box12112_19_gram182_run0_eq

def box12112_19_gram182 : Tree 12 := .close 8 0x71967683918393628632813261322130
private theorem box12112_19_gram182_checked : box12112_19_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram182_run (by decide +kernel)

def box12112_19_gram172 : Tree 12 := .split 1 0x9285 2 3 (35731170198992) box12112_19_gram173 box12112_19_gram182
private theorem box12112_19_gram172_checked : box12112_19_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram160_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram172_run box12112_19_gram172_left_eq box12112_19_gram172_right_eq box12112_19_gram173_checked box12112_19_gram182_checked

def box12112_19_gram160 : Tree 12 := .split 0 0x0 3 6 (-18512424242896) box12112_19_gram161 box12112_19_gram172
private theorem box12112_19_gram160_checked : box12112_19_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram160_run box12112_19_gram160_left_eq box12112_19_gram160_right_eq box12112_19_gram161_checked box12112_19_gram172_checked

def box12112_19_gram158 : Tree 12 := .split 0 0x0 2 8 (-184480615712391) box12112_19_gram159 box12112_19_gram160
private theorem box12112_19_gram158_checked : box12112_19_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram158_run box12112_19_gram158_left_eq box12112_19_gram158_right_eq box12112_19_gram159_checked box12112_19_gram160_checked

private def box12112_19_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram157_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram183_run0 : Option (Grid 12) := box12112_19_gram183_run0Rows.map Grid.ofRows
private theorem box12112_19_gram183_run0_eq : (box12112_19_gram157_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram183_run0 := by decide +kernel

private theorem box12112_19_gram183_run : box12112_19_gram157_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram183_run0 :=
  box12112_19_gram183_run0_eq

def box12112_19_gram183 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram183_checked : box12112_19_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram183_run (by decide +kernel)

def box12112_19_gram157 : Tree 12 := .split 0 0x0 2 3 (47601019977216) box12112_19_gram158 box12112_19_gram183
private theorem box12112_19_gram157_checked : box12112_19_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram157_run box12112_19_gram157_left_eq box12112_19_gram157_right_eq box12112_19_gram158_checked box12112_19_gram183_checked

private theorem box12112_19_gram184_run : box12112_19_gram156_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram156_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram156_right

private def box12112_19_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram156_right 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram184_left : Option (Grid 12) := box12112_19_gram184_leftRows.map Grid.ofRows
private theorem box12112_19_gram184_left_eq : splitChild? row12112Orientation.signs box12112_19_gram156_right 0 0 2 3 (47601019977216) false = box12112_19_gram184_left := by decide +kernel

private def box12112_19_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram156_right 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram184_right : Option (Grid 12) := box12112_19_gram184_rightRows.map Grid.ofRows
private theorem box12112_19_gram184_right_eq : splitChild? row12112Orientation.signs box12112_19_gram156_right 0 0 2 3 (47601019977216) true = box12112_19_gram184_right := by decide +kernel

private def box12112_19_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram184_left.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_19_gram185_run0 : Option (Grid 12) := box12112_19_gram185_run0Rows.map Grid.ofRows
private theorem box12112_19_gram185_run0_eq : (box12112_19_gram184_left.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_19_gram185_run0 := by decide +kernel

private theorem box12112_19_gram185_run : box12112_19_gram184_left.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_19_gram185_run0 :=
  box12112_19_gram185_run0_eq

private def box12112_19_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram185_run0 0 0 2 8 (-184529626984457) false).map Grid.toRows)
private def box12112_19_gram185_left : Option (Grid 12) := box12112_19_gram185_leftRows.map Grid.ofRows
private theorem box12112_19_gram185_left_eq : splitChild? row12112Orientation.signs box12112_19_gram185_run0 0 0 2 8 (-184529626984457) false = box12112_19_gram185_left := by decide +kernel

private def box12112_19_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram185_run0 0 0 2 8 (-184529626984457) true).map Grid.toRows)
private def box12112_19_gram185_right : Option (Grid 12) := box12112_19_gram185_rightRows.map Grid.ofRows
private theorem box12112_19_gram185_right_eq : splitChild? row12112Orientation.signs box12112_19_gram185_run0 0 0 2 8 (-184529626984457) true = box12112_19_gram185_right := by decide +kernel

private def box12112_19_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram185_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram186_run0 : Option (Grid 12) := box12112_19_gram186_run0Rows.map Grid.ofRows
private theorem box12112_19_gram186_run0_eq : (box12112_19_gram185_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram186_run0 := by decide +kernel

private theorem box12112_19_gram186_run : box12112_19_gram185_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram186_run0 :=
  box12112_19_gram186_run0_eq

def box12112_19_gram186 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram186_checked : box12112_19_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram186_run (by decide +kernel)

private theorem box12112_19_gram187_run : box12112_19_gram185_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram185_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram185_right

private def box12112_19_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram185_right 0 0 3 6 (5276488015076) false).map Grid.toRows)
private def box12112_19_gram187_left : Option (Grid 12) := box12112_19_gram187_leftRows.map Grid.ofRows
private theorem box12112_19_gram187_left_eq : splitChild? row12112Orientation.signs box12112_19_gram185_right 0 0 3 6 (5276488015076) false = box12112_19_gram187_left := by decide +kernel

private def box12112_19_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram185_right 0 0 3 6 (5276488015076) true).map Grid.toRows)
private def box12112_19_gram187_right : Option (Grid 12) := box12112_19_gram187_rightRows.map Grid.ofRows
private theorem box12112_19_gram187_right_eq : splitChild? row12112Orientation.signs box12112_19_gram185_right 0 0 3 6 (5276488015076) true = box12112_19_gram187_right := by decide +kernel

private def box12112_19_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram187_left.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_19_gram188_run0 : Option (Grid 12) := box12112_19_gram188_run0Rows.map Grid.ofRows
private theorem box12112_19_gram188_run0_eq : (box12112_19_gram187_left.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_19_gram188_run0 := by decide +kernel

private theorem box12112_19_gram188_run : box12112_19_gram187_left.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_19_gram188_run0 :=
  box12112_19_gram188_run0_eq

private def box12112_19_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram188_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram188_left : Option (Grid 12) := box12112_19_gram188_leftRows.map Grid.ofRows
private theorem box12112_19_gram188_left_eq : splitChild? row12112Orientation.signs box12112_19_gram188_run0 0 0 2 3 (35731170198992) false = box12112_19_gram188_left := by decide +kernel

private def box12112_19_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram188_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram188_right : Option (Grid 12) := box12112_19_gram188_rightRows.map Grid.ofRows
private theorem box12112_19_gram188_right_eq : splitChild? row12112Orientation.signs box12112_19_gram188_run0 0 0 2 3 (35731170198992) true = box12112_19_gram188_right := by decide +kernel

private def box12112_19_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram188_left.bind (run row12112Orientation.signs 8 0x75634210b38776837283b86386322130))).map Grid.toRows)
private def box12112_19_gram189_run0 : Option (Grid 12) := box12112_19_gram189_run0Rows.map Grid.ofRows
private theorem box12112_19_gram189_run0_eq : (box12112_19_gram188_left.bind (run row12112Orientation.signs 8 0x75634210b38776837283b86386322130)) = box12112_19_gram189_run0 := by decide +kernel

private theorem box12112_19_gram189_run : box12112_19_gram188_left.bind (run row12112Orientation.signs 8 0x75634210b38776837283b86386322130) = box12112_19_gram189_run0 :=
  box12112_19_gram189_run0_eq

private def box12112_19_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram189_run0 0 0 2 8 (-173053319372765) false).map Grid.toRows)
private def box12112_19_gram189_left : Option (Grid 12) := box12112_19_gram189_leftRows.map Grid.ofRows
private theorem box12112_19_gram189_left_eq : splitChild? row12112Orientation.signs box12112_19_gram189_run0 0 0 2 8 (-173053319372765) false = box12112_19_gram189_left := by decide +kernel

private def box12112_19_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram189_run0 0 0 2 8 (-173053319372765) true).map Grid.toRows)
private def box12112_19_gram189_right : Option (Grid 12) := box12112_19_gram189_rightRows.map Grid.ofRows
private theorem box12112_19_gram189_right_eq : splitChild? row12112Orientation.signs box12112_19_gram189_run0 0 0 2 8 (-173053319372765) true = box12112_19_gram189_right := by decide +kernel

private def box12112_19_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram189_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram190_run0 : Option (Grid 12) := box12112_19_gram190_run0Rows.map Grid.ofRows
private theorem box12112_19_gram190_run0_eq : (box12112_19_gram189_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram190_run0 := by decide +kernel

private theorem box12112_19_gram190_run : box12112_19_gram189_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram190_run0 :=
  box12112_19_gram190_run0_eq

def box12112_19_gram190 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram190_checked : box12112_19_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram190_run (by decide +kernel)

private def box12112_19_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram189_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3727285b173b263753272855082))).map Grid.toRows)
private def box12112_19_gram191_run0 : Option (Grid 12) := box12112_19_gram191_run0Rows.map Grid.ofRows
private theorem box12112_19_gram191_run0_eq : (box12112_19_gram189_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3727285b173b263753272855082)) = box12112_19_gram191_run0 := by decide +kernel

private theorem box12112_19_gram191_run : box12112_19_gram189_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3727285b173b263753272855082) = box12112_19_gram191_run0 :=
  box12112_19_gram191_run0_eq

private def box12112_19_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram191_run0 0 0 3 6 (-670740049417) false).map Grid.toRows)
private def box12112_19_gram191_left : Option (Grid 12) := box12112_19_gram191_leftRows.map Grid.ofRows
private theorem box12112_19_gram191_left_eq : splitChild? row12112Orientation.signs box12112_19_gram191_run0 0 0 3 6 (-670740049417) false = box12112_19_gram191_left := by decide +kernel

private def box12112_19_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram191_run0 0 0 3 6 (-670740049417) true).map Grid.toRows)
private def box12112_19_gram191_right : Option (Grid 12) := box12112_19_gram191_rightRows.map Grid.ofRows
private theorem box12112_19_gram191_right_eq : splitChild? row12112Orientation.signs box12112_19_gram191_run0 0 0 3 6 (-670740049417) true = box12112_19_gram191_right := by decide +kernel

private def box12112_19_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram191_left.bind (run row12112Orientation.signs 15 0xb2639286a8b57285b863b5637563b3727285768386737563863276326532))).map Grid.toRows)
private def box12112_19_gram192_run0 : Option (Grid 12) := box12112_19_gram192_run0Rows.map Grid.ofRows
private theorem box12112_19_gram192_run0_eq : (box12112_19_gram191_left.bind (run row12112Orientation.signs 15 0xb2639286a8b57285b863b5637563b3727285768386737563863276326532)) = box12112_19_gram192_run0 := by decide +kernel

private theorem box12112_19_gram192_run : box12112_19_gram191_left.bind (run row12112Orientation.signs 15 0xb2639286a8b57285b863b5637563b3727285768386737563863276326532) = box12112_19_gram192_run0 :=
  box12112_19_gram192_run0_eq

private def box12112_19_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram192_run0 0 0 2 3 (29796245309880) false).map Grid.toRows)
private def box12112_19_gram192_left : Option (Grid 12) := box12112_19_gram192_leftRows.map Grid.ofRows
private theorem box12112_19_gram192_left_eq : splitChild? row12112Orientation.signs box12112_19_gram192_run0 0 0 2 3 (29796245309880) false = box12112_19_gram192_left := by decide +kernel

private def box12112_19_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram192_run0 0 0 2 3 (29796245309880) true).map Grid.toRows)
private def box12112_19_gram192_right : Option (Grid 12) := box12112_19_gram192_rightRows.map Grid.ofRows
private theorem box12112_19_gram192_right_eq : splitChild? row12112Orientation.signs box12112_19_gram192_run0 0 0 2 3 (29796245309880) true = box12112_19_gram192_right := by decide +kernel

private def box12112_19_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram192_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b1327132a051a150a0b89286a8b57285a085a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132803260322130))).map Grid.toRows)
private def box12112_19_gram193_run0 : Option (Grid 12) := box12112_19_gram193_run0Rows.map Grid.ofRows
private theorem box12112_19_gram193_run0_eq : (box12112_19_gram192_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b1327132a051a150a0b89286a8b57285a085a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132803260322130)) = box12112_19_gram193_run0 := by decide +kernel

private def box12112_19_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram193_run0.bind (run row12112Orientation.signs 16 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063))).map Grid.toRows)
private def box12112_19_gram193_run32 : Option (Grid 12) := box12112_19_gram193_run32Rows.map Grid.ofRows
private theorem box12112_19_gram193_run32_eq : (box12112_19_gram193_run0.bind (run row12112Orientation.signs 16 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063)) = box12112_19_gram193_run32 := by decide +kernel

private theorem box12112_19_gram193_run : box12112_19_gram192_left.bind (run row12112Orientation.signs 48 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b1327132a051a150a0b89286a8b57285a085a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132803260322130) = box12112_19_gram193_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b1327132a051a150a0b89286a8b57285a085a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132803260322130 box12112_19_gram193_run0_eq (box12112_19_gram193_run32_eq)

def box12112_19_gram193 : Tree 12 := .close 48 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b1327132a051a150a0b89286a8b57285a085a1947283b863b5637563b2635163b0635382b3729172506286528632653271326132803260322130
private theorem box12112_19_gram193_checked : box12112_19_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram193_run (by decide +kernel)

private def box12112_19_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram192_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56351635382b3729172b13261322130))).map Grid.toRows)
private def box12112_19_gram194_run0 : Option (Grid 12) := box12112_19_gram194_run0Rows.map Grid.ofRows
private theorem box12112_19_gram194_run0_eq : (box12112_19_gram192_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56351635382b3729172b13261322130)) = box12112_19_gram194_run0 := by decide +kernel

private theorem box12112_19_gram194_run : box12112_19_gram192_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56351635382b3729172b13261322130) = box12112_19_gram194_run0 :=
  box12112_19_gram194_run0_eq

def box12112_19_gram194 : Tree 12 := .close 10 0xb1a5a194b56351635382b3729172b13261322130
private theorem box12112_19_gram194_checked : box12112_19_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram194_run (by decide +kernel)

def box12112_19_gram192 : Tree 12 := .split 15 0xb2639286a8b57285b863b5637563b3727285768386737563863276326532 2 3 (29796245309880) box12112_19_gram193 box12112_19_gram194
private theorem box12112_19_gram192_checked : box12112_19_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram192_run box12112_19_gram192_left_eq box12112_19_gram192_right_eq box12112_19_gram193_checked box12112_19_gram194_checked

private def box12112_19_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram191_right.bind (run row12112Orientation.signs 32 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b432927142514051431054bab563b263b3729172b432713242514051431054ba928672858673b5637563b263b372405154ba72857683b5637563b2635163b37250627632653261326032))).map Grid.toRows)
private def box12112_19_gram195_run0 : Option (Grid 12) := box12112_19_gram195_run0Rows.map Grid.ofRows
private theorem box12112_19_gram195_run0_eq : (box12112_19_gram191_right.bind (run row12112Orientation.signs 32 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b432927142514051431054bab563b263b3729172b432713242514051431054ba928672858673b5637563b263b372405154ba72857683b5637563b2635163b37250627632653261326032)) = box12112_19_gram195_run0 := by decide +kernel

private def box12112_19_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram195_run0.bind (run row12112Orientation.signs 27 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b4329271425140514310))).map Grid.toRows)
private def box12112_19_gram195_run32 : Option (Grid 12) := box12112_19_gram195_run32Rows.map Grid.ofRows
private theorem box12112_19_gram195_run32_eq : (box12112_19_gram195_run0.bind (run row12112Orientation.signs 27 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b4329271425140514310)) = box12112_19_gram195_run32 := by decide +kernel

private theorem box12112_19_gram195_run : box12112_19_gram191_right.bind (run row12112Orientation.signs 59 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b432927142514051431054bab563b263b3729172b432713242514051431054ba928672858673b5637563b263b372405154ba72857683b5637563b2635163b37250627632653261326032) = box12112_19_gram195_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b432927142514051431054bab563b263b3729172b432713242514051431054ba928672858673b5637563b263b372405154ba72857683b5637563b2635163b37250627632653261326032 box12112_19_gram195_run0_eq (box12112_19_gram195_run32_eq)

def box12112_19_gram195 : Tree 12 := .close 59 0x6194917474b2b43274326432743142314310429643b2b372b432423140316450431054bab563b26343b2b372b432927142514051431054bab563b263b3729172b432713242514051431054ba928672858673b5637563b263b372405154ba72857683b5637563b2635163b37250627632653261326032
private theorem box12112_19_gram195_checked : box12112_19_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram195_run (by decide +kernel)

def box12112_19_gram191 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b3727285b173b263753272855082 3 6 (-670740049417) box12112_19_gram192 box12112_19_gram195
private theorem box12112_19_gram191_checked : box12112_19_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram191_run box12112_19_gram191_left_eq box12112_19_gram191_right_eq box12112_19_gram192_checked box12112_19_gram195_checked

def box12112_19_gram189 : Tree 12 := .split 8 0x75634210b38776837283b86386322130 2 8 (-173053319372765) box12112_19_gram190 box12112_19_gram191
private theorem box12112_19_gram189_checked : box12112_19_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram189_run box12112_19_gram189_left_eq box12112_19_gram189_right_eq box12112_19_gram190_checked box12112_19_gram191_checked

private def box12112_19_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram188_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130))).map Grid.toRows)
private def box12112_19_gram196_run0 : Option (Grid 12) := box12112_19_gram196_run0Rows.map Grid.ofRows
private theorem box12112_19_gram196_run0_eq : (box12112_19_gram188_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130)) = box12112_19_gram196_run0 := by decide +kernel

private theorem box12112_19_gram196_run : box12112_19_gram188_right.bind (run row12112Orientation.signs 8 0x81969183936286328132613292712130) = box12112_19_gram196_run0 :=
  box12112_19_gram196_run0_eq

def box12112_19_gram196 : Tree 12 := .close 8 0x81969183936286328132613292712130
private theorem box12112_19_gram196_checked : box12112_19_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram196_run (by decide +kernel)

def box12112_19_gram188 : Tree 12 := .split 3 0x728575637683 2 3 (35731170198992) box12112_19_gram189 box12112_19_gram196
private theorem box12112_19_gram188_checked : box12112_19_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram188_run box12112_19_gram188_left_eq box12112_19_gram188_right_eq box12112_19_gram189_checked box12112_19_gram196_checked

private def box12112_19_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram187_right.bind (run row12112Orientation.signs 4 0x7285756376835163))).map Grid.toRows)
private def box12112_19_gram197_run0 : Option (Grid 12) := box12112_19_gram197_run0Rows.map Grid.ofRows
private theorem box12112_19_gram197_run0_eq : (box12112_19_gram187_right.bind (run row12112Orientation.signs 4 0x7285756376835163)) = box12112_19_gram197_run0 := by decide +kernel

private theorem box12112_19_gram197_run : box12112_19_gram187_right.bind (run row12112Orientation.signs 4 0x7285756376835163) = box12112_19_gram197_run0 :=
  box12112_19_gram197_run0_eq

private def box12112_19_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram197_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram197_left : Option (Grid 12) := box12112_19_gram197_leftRows.map Grid.ofRows
private theorem box12112_19_gram197_left_eq : splitChild? row12112Orientation.signs box12112_19_gram197_run0 0 0 2 3 (35731170198992) false = box12112_19_gram197_left := by decide +kernel

private def box12112_19_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram197_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram197_right : Option (Grid 12) := box12112_19_gram197_rightRows.map Grid.ofRows
private theorem box12112_19_gram197_right_eq : splitChild? row12112Orientation.signs box12112_19_gram197_run0 0 0 2 3 (35731170198992) true = box12112_19_gram197_right := by decide +kernel

private def box12112_19_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram197_left.bind (run row12112Orientation.signs 10 0x4210728375635163506286326532613251322130))).map Grid.toRows)
private def box12112_19_gram198_run0 : Option (Grid 12) := box12112_19_gram198_run0Rows.map Grid.ofRows
private theorem box12112_19_gram198_run0_eq : (box12112_19_gram197_left.bind (run row12112Orientation.signs 10 0x4210728375635163506286326532613251322130)) = box12112_19_gram198_run0 := by decide +kernel

private theorem box12112_19_gram198_run : box12112_19_gram197_left.bind (run row12112Orientation.signs 10 0x4210728375635163506286326532613251322130) = box12112_19_gram198_run0 :=
  box12112_19_gram198_run0_eq

private def box12112_19_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram198_run0 0 0 2 8 (-173053319372765) false).map Grid.toRows)
private def box12112_19_gram198_left : Option (Grid 12) := box12112_19_gram198_leftRows.map Grid.ofRows
private theorem box12112_19_gram198_left_eq : splitChild? row12112Orientation.signs box12112_19_gram198_run0 0 0 2 8 (-173053319372765) false = box12112_19_gram198_left := by decide +kernel

private def box12112_19_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram198_run0 0 0 2 8 (-173053319372765) true).map Grid.toRows)
private def box12112_19_gram198_right : Option (Grid 12) := box12112_19_gram198_rightRows.map Grid.ofRows
private theorem box12112_19_gram198_right_eq : splitChild? row12112Orientation.signs box12112_19_gram198_run0 0 0 2 8 (-173053319372765) true = box12112_19_gram198_right := by decide +kernel

private def box12112_19_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram198_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram199_run0 : Option (Grid 12) := box12112_19_gram199_run0Rows.map Grid.ofRows
private theorem box12112_19_gram199_run0_eq : (box12112_19_gram198_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram199_run0 := by decide +kernel

private theorem box12112_19_gram199_run : box12112_19_gram198_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram199_run0 :=
  box12112_19_gram199_run0_eq

def box12112_19_gram199 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram199_checked : box12112_19_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram199_run (by decide +kernel)

private def box12112_19_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram198_right.bind (run row12112Orientation.signs 25 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b3727532b263b3727285b263753272855082))).map Grid.toRows)
private def box12112_19_gram200_run0 : Option (Grid 12) := box12112_19_gram200_run0Rows.map Grid.ofRows
private theorem box12112_19_gram200_run0_eq : (box12112_19_gram198_right.bind (run row12112Orientation.signs 25 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b3727532b263b3727285b263753272855082)) = box12112_19_gram200_run0 := by decide +kernel

private theorem box12112_19_gram200_run : box12112_19_gram198_right.bind (run row12112Orientation.signs 25 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b3727532b263b3727285b263753272855082) = box12112_19_gram200_run0 :=
  box12112_19_gram200_run0_eq

private def box12112_19_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram200_run0 0 0 3 6 (11223716079569) false).map Grid.toRows)
private def box12112_19_gram200_left : Option (Grid 12) := box12112_19_gram200_leftRows.map Grid.ofRows
private theorem box12112_19_gram200_left_eq : splitChild? row12112Orientation.signs box12112_19_gram200_run0 0 0 3 6 (11223716079569) false = box12112_19_gram200_left := by decide +kernel

private def box12112_19_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram200_run0 0 0 3 6 (11223716079569) true).map Grid.toRows)
private def box12112_19_gram200_right : Option (Grid 12) := box12112_19_gram200_rightRows.map Grid.ofRows
private theorem box12112_19_gram200_right_eq : splitChild? row12112Orientation.signs box12112_19_gram200_run0 0 0 3 6 (11223716079569) true = box12112_19_gram200_right := by decide +kernel

private def box12112_19_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram200_left.bind (run row12112Orientation.signs 32 0x819661949174816374b29172b43274327431423143104296928643659265713264514051645054ba9586b43242514310405154ba8673b56351638632763261326032))).map Grid.toRows)
private def box12112_19_gram201_run0 : Option (Grid 12) := box12112_19_gram201_run0Rows.map Grid.ofRows
private theorem box12112_19_gram201_run0_eq : (box12112_19_gram200_left.bind (run row12112Orientation.signs 32 0x819661949174816374b29172b43274327431423143104296928643659265713264514051645054ba9586b43242514310405154ba8673b56351638632763261326032)) = box12112_19_gram201_run0 := by decide +kernel

private def box12112_19_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram201_run0.bind (run row12112Orientation.signs 1 0x8196))).map Grid.toRows)
private def box12112_19_gram201_run32 : Option (Grid 12) := box12112_19_gram201_run32Rows.map Grid.ofRows
private theorem box12112_19_gram201_run32_eq : (box12112_19_gram201_run0.bind (run row12112Orientation.signs 1 0x8196)) = box12112_19_gram201_run32 := by decide +kernel

private theorem box12112_19_gram201_run : box12112_19_gram200_left.bind (run row12112Orientation.signs 33 0x819661949174816374b29172b43274327431423143104296928643659265713264514051645054ba9586b43242514310405154ba8673b56351638632763261326032) = box12112_19_gram201_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x819661949174816374b29172b43274327431423143104296928643659265713264514051645054ba9586b43242514310405154ba8673b56351638632763261326032 box12112_19_gram201_run0_eq (box12112_19_gram201_run32_eq)

def box12112_19_gram201 : Tree 12 := .close 33 0x819661949174816374b29172b43274327431423143104296928643659265713264514051645054ba9586b43242514310405154ba8673b56351638632763261326032
private theorem box12112_19_gram201_checked : box12112_19_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram201_run (by decide +kernel)

private def box12112_19_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram200_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372b43242514051431054ba7285b5637563b2635163b3726532b43242514051431054ba958653869286728576838673b5637563b2635163b3727632653261324051))).map Grid.toRows)
private def box12112_19_gram202_run0 : Option (Grid 12) := box12112_19_gram202_run0Rows.map Grid.ofRows
private theorem box12112_19_gram202_run0_eq : (box12112_19_gram200_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372b43242514051431054ba7285b5637563b2635163b3726532b43242514051431054ba958653869286728576838673b5637563b2635163b3727632653261324051)) = box12112_19_gram202_run0 := by decide +kernel

private def box12112_19_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram202_run0.bind (run row12112Orientation.signs 22 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372))).map Grid.toRows)
private def box12112_19_gram202_run32 : Option (Grid 12) := box12112_19_gram202_run32Rows.map Grid.ofRows
private theorem box12112_19_gram202_run32_eq : (box12112_19_gram202_run0.bind (run row12112Orientation.signs 22 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372)) = box12112_19_gram202_run32 := by decide +kernel

private theorem box12112_19_gram202_run : box12112_19_gram200_right.bind (run row12112Orientation.signs 54 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372b43242514051431054ba7285b5637563b2635163b3726532b43242514051431054ba958653869286728576838673b5637563b2635163b3727632653261324051) = box12112_19_gram202_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372b43242514051431054ba7285b5637563b2635163b3726532b43242514051431054ba958653869286728576838673b5637563b2635163b3727632653261324051 box12112_19_gram202_run0_eq (box12112_19_gram202_run32_eq)

def box12112_19_gram202 : Tree 12 := .close 54 0xb1a4a154b432b132431054ba42969265b1a4a154b2636453b372b43242314031431054bab563b26343b2b372b43242514051431054ba7285b5637563b2635163b3726532b43242514051431054ba958653869286728576838673b5637563b2635163b3727632653261324051
private theorem box12112_19_gram202_checked : box12112_19_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram202_run (by decide +kernel)

def box12112_19_gram200 : Tree 12 := .split 25 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b3727532b263b3727285b263753272855082 3 6 (11223716079569) box12112_19_gram201 box12112_19_gram202
private theorem box12112_19_gram200_checked : box12112_19_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram200_run box12112_19_gram200_left_eq box12112_19_gram200_right_eq box12112_19_gram201_checked box12112_19_gram202_checked

def box12112_19_gram198 : Tree 12 := .split 10 0x4210728375635163506286326532613251322130 2 8 (-173053319372765) box12112_19_gram199 box12112_19_gram200
private theorem box12112_19_gram198_checked : box12112_19_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram198_run box12112_19_gram198_left_eq box12112_19_gram198_right_eq box12112_19_gram199_checked box12112_19_gram200_checked

private def box12112_19_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram197_right.bind (run row12112Orientation.signs 10 0x8196918386535382936286328132613292712130))).map Grid.toRows)
private def box12112_19_gram203_run0 : Option (Grid 12) := box12112_19_gram203_run0Rows.map Grid.ofRows
private theorem box12112_19_gram203_run0_eq : (box12112_19_gram197_right.bind (run row12112Orientation.signs 10 0x8196918386535382936286328132613292712130)) = box12112_19_gram203_run0 := by decide +kernel

private theorem box12112_19_gram203_run : box12112_19_gram197_right.bind (run row12112Orientation.signs 10 0x8196918386535382936286328132613292712130) = box12112_19_gram203_run0 :=
  box12112_19_gram203_run0_eq

def box12112_19_gram203 : Tree 12 := .close 10 0x8196918386535382936286328132613292712130
private theorem box12112_19_gram203_checked : box12112_19_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram197_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram203_run (by decide +kernel)

def box12112_19_gram197 : Tree 12 := .split 4 0x7285756376835163 2 3 (35731170198992) box12112_19_gram198 box12112_19_gram203
private theorem box12112_19_gram197_checked : box12112_19_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram197_run box12112_19_gram197_left_eq box12112_19_gram197_right_eq box12112_19_gram198_checked box12112_19_gram203_checked

def box12112_19_gram187 : Tree 12 := .split 0 0x0 3 6 (5276488015076) box12112_19_gram188 box12112_19_gram197
private theorem box12112_19_gram187_checked : box12112_19_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram187_run box12112_19_gram187_left_eq box12112_19_gram187_right_eq box12112_19_gram188_checked box12112_19_gram197_checked

def box12112_19_gram185 : Tree 12 := .split 4 0x5162653261322130 2 8 (-184529626984457) box12112_19_gram186 box12112_19_gram187
private theorem box12112_19_gram185_checked : box12112_19_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram185_run box12112_19_gram185_left_eq box12112_19_gram185_right_eq box12112_19_gram186_checked box12112_19_gram187_checked

private def box12112_19_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram184_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram204_run0 : Option (Grid 12) := box12112_19_gram204_run0Rows.map Grid.ofRows
private theorem box12112_19_gram204_run0_eq : (box12112_19_gram184_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram204_run0 := by decide +kernel

private theorem box12112_19_gram204_run : box12112_19_gram184_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram204_run0 :=
  box12112_19_gram204_run0_eq

def box12112_19_gram204 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram204_checked : box12112_19_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram204_run (by decide +kernel)

def box12112_19_gram184 : Tree 12 := .split 0 0x0 2 3 (47601019977216) box12112_19_gram185 box12112_19_gram204
private theorem box12112_19_gram184_checked : box12112_19_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram184_run box12112_19_gram184_left_eq box12112_19_gram184_right_eq box12112_19_gram185_checked box12112_19_gram204_checked

def box12112_19_gram156 : Tree 12 := .split 0 0x0 3 6 (-6617968113910) box12112_19_gram157 box12112_19_gram184
theorem box12112_19_gram156_checked : box12112_19_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram156_run box12112_19_gram156_left_eq box12112_19_gram156_right_eq box12112_19_gram157_checked box12112_19_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
