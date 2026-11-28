module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram174_right.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_14_gram204_run0 : Option (Grid 12) := box12112_14_gram204_run0Rows.map Grid.ofRows
private theorem box12112_14_gram204_run0_eq : (box12112_14_gram174_right.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_14_gram204_run0 := by decide +kernel

private theorem box12112_14_gram204_run : box12112_14_gram174_right.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_14_gram204_run0 :=
  box12112_14_gram204_run0_eq

private def box12112_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram204_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram204_left : Option (Grid 12) := box12112_14_gram204_leftRows.map Grid.ofRows
private theorem box12112_14_gram204_left_eq : splitChild? row12112Orientation.signs box12112_14_gram204_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram204_left := by decide +kernel

private def box12112_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram204_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram204_right : Option (Grid 12) := box12112_14_gram204_rightRows.map Grid.ofRows
private theorem box12112_14_gram204_right_eq : splitChild? row12112Orientation.signs box12112_14_gram204_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram204_right := by decide +kernel

private def box12112_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram204_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_14_gram205_run0 : Option (Grid 12) := box12112_14_gram205_run0Rows.map Grid.ofRows
private theorem box12112_14_gram205_run0_eq : (box12112_14_gram204_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_14_gram205_run0 := by decide +kernel

private theorem box12112_14_gram205_run : box12112_14_gram204_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_14_gram205_run0 :=
  box12112_14_gram205_run0_eq

private def box12112_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram205_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram205_left : Option (Grid 12) := box12112_14_gram205_leftRows.map Grid.ofRows
private theorem box12112_14_gram205_left_eq : splitChild? row12112Orientation.signs box12112_14_gram205_run0 0 0 2 3 (35287065292926) false = box12112_14_gram205_left := by decide +kernel

private def box12112_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram205_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram205_right : Option (Grid 12) := box12112_14_gram205_rightRows.map Grid.ofRows
private theorem box12112_14_gram205_right_eq : splitChild? row12112Orientation.signs box12112_14_gram205_run0 0 0 2 3 (35287065292926) true = box12112_14_gram205_right := by decide +kernel

private def box12112_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram205_left.bind (run row12112Orientation.signs 5 0x42107683728351322130))).map Grid.toRows)
private def box12112_14_gram206_run0 : Option (Grid 12) := box12112_14_gram206_run0Rows.map Grid.ofRows
private theorem box12112_14_gram206_run0_eq : (box12112_14_gram205_left.bind (run row12112Orientation.signs 5 0x42107683728351322130)) = box12112_14_gram206_run0 := by decide +kernel

private theorem box12112_14_gram206_run : box12112_14_gram205_left.bind (run row12112Orientation.signs 5 0x42107683728351322130) = box12112_14_gram206_run0 :=
  box12112_14_gram206_run0_eq

private def box12112_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram206_run0 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram206_left : Option (Grid 12) := box12112_14_gram206_leftRows.map Grid.ofRows
private theorem box12112_14_gram206_left_eq : splitChild? row12112Orientation.signs box12112_14_gram206_run0 0 0 3 6 (3140040204500) false = box12112_14_gram206_left := by decide +kernel

private def box12112_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram206_run0 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram206_right : Option (Grid 12) := box12112_14_gram206_rightRows.map Grid.ofRows
private theorem box12112_14_gram206_right_eq : splitChild? row12112Orientation.signs box12112_14_gram206_run0 0 0 3 6 (3140040204500) true = box12112_14_gram206_right := by decide +kernel

private def box12112_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram206_left.bind (run row12112Orientation.signs 18 0xb263b3728673b263b372b173b263b3727632728372857532728575635163763265326132))).map Grid.toRows)
private def box12112_14_gram207_run0 : Option (Grid 12) := box12112_14_gram207_run0Rows.map Grid.ofRows
private theorem box12112_14_gram207_run0_eq : (box12112_14_gram206_left.bind (run row12112Orientation.signs 18 0xb263b3728673b263b372b173b263b3727632728372857532728575635163763265326132)) = box12112_14_gram207_run0 := by decide +kernel

private theorem box12112_14_gram207_run : box12112_14_gram206_left.bind (run row12112Orientation.signs 18 0xb263b3728673b263b372b173b263b3727632728372857532728575635163763265326132) = box12112_14_gram207_run0 :=
  box12112_14_gram207_run0_eq

private def box12112_14_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram207_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram207_left : Option (Grid 12) := box12112_14_gram207_leftRows.map Grid.ofRows
private theorem box12112_14_gram207_left_eq : splitChild? row12112Orientation.signs box12112_14_gram207_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram207_left := by decide +kernel

private def box12112_14_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram207_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram207_right : Option (Grid 12) := box12112_14_gram207_rightRows.map Grid.ofRows
private theorem box12112_14_gram207_right_eq : splitChild? row12112Orientation.signs box12112_14_gram207_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram207_right := by decide +kernel

private def box12112_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram207_left.bind (run row12112Orientation.signs 32 0xa254a2b342b3546342636432a341431054baa142b43242314031431043b24251405154bab4324310403143b2425154bab432425154bab563b263b372b263b372a3b6b263b3727283b2635082b372))).map Grid.toRows)
private def box12112_14_gram208_run0 : Option (Grid 12) := box12112_14_gram208_run0Rows.map Grid.ofRows
private theorem box12112_14_gram208_run0_eq : (box12112_14_gram207_left.bind (run row12112Orientation.signs 32 0xa254a2b342b3546342636432a341431054baa142b43242314031431043b24251405154bab4324310403143b2425154bab432425154bab563b263b372b263b372a3b6b263b3727283b2635082b372)) = box12112_14_gram208_run0 := by decide +kernel

private def box12112_14_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram208_run0.bind (run row12112Orientation.signs 7 0xa254a2b342b3546342636432a341))).map Grid.toRows)
private def box12112_14_gram208_run32 : Option (Grid 12) := box12112_14_gram208_run32Rows.map Grid.ofRows
private theorem box12112_14_gram208_run32_eq : (box12112_14_gram208_run0.bind (run row12112Orientation.signs 7 0xa254a2b342b3546342636432a341)) = box12112_14_gram208_run32 := by decide +kernel

private theorem box12112_14_gram208_run : box12112_14_gram207_left.bind (run row12112Orientation.signs 39 0xa254a2b342b3546342636432a341431054baa142b43242314031431043b24251405154bab4324310403143b2425154bab432425154bab563b263b372b263b372a3b6b263b3727283b2635082b372) = box12112_14_gram208_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa254a2b342b3546342636432a341431054baa142b43242314031431043b24251405154bab4324310403143b2425154bab432425154bab563b263b372b263b372a3b6b263b3727283b2635082b372 box12112_14_gram208_run0_eq (box12112_14_gram208_run32_eq)

def box12112_14_gram208 : Tree 12 := .close 39 0xa254a2b342b3546342636432a341431054baa142b43242314031431043b24251405154bab4324310403143b2425154bab432425154bab563b263b372b263b372a3b6b263b3727283b2635082b372
private theorem box12112_14_gram208_checked : box12112_14_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram208_run (by decide +kernel)

private def box12112_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram207_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b873b563b372a15281325132a2b85386a8b57283b873b563b263816351635382b372b8328632b132))).map Grid.toRows)
private def box12112_14_gram209_run0 : Option (Grid 12) := box12112_14_gram209_run0Rows.map Grid.ofRows
private theorem box12112_14_gram209_run0_eq : (box12112_14_gram207_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b873b563b372a15281325132a2b85386a8b57283b873b563b263816351635382b372b8328632b132)) = box12112_14_gram209_run0 := by decide +kernel

private theorem box12112_14_gram209_run : box12112_14_gram207_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b873b563b372a15281325132a2b85386a8b57283b873b563b263816351635382b372b8328632b132) = box12112_14_gram209_run0 :=
  box12112_14_gram209_run0_eq

def box12112_14_gram209 : Tree 12 := .close 24 0x51baa1b8a8b5b1a5b873b563b372a15281325132a2b85386a8b57283b873b563b263816351635382b372b8328632b132
private theorem box12112_14_gram209_checked : box12112_14_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram209_run (by decide +kernel)

def box12112_14_gram207 : Tree 12 := .split 18 0xb263b3728673b263b372b173b263b3727632728372857532728575635163763265326132 2 8 (-148617386513094) box12112_14_gram208 box12112_14_gram209
private theorem box12112_14_gram207_checked : box12112_14_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram207_run box12112_14_gram207_left_eq box12112_14_gram207_right_eq box12112_14_gram208_checked box12112_14_gram209_checked

private def box12112_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram206_right.bind (run row12112Orientation.signs 32 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031431076b3b263726343b2b3724251403154bab563b26343b2b372425154ba76b3b563b263b372b263b3727283b263b3727285753272857563b263516365326132))).map Grid.toRows)
private def box12112_14_gram210_run0 : Option (Grid 12) := box12112_14_gram210_run0Rows.map Grid.ofRows
private theorem box12112_14_gram210_run0_eq : (box12112_14_gram206_right.bind (run row12112Orientation.signs 32 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031431076b3b263726343b2b3724251403154bab563b26343b2b372425154ba76b3b563b263b372b263b3727283b263b3727285753272857563b263516365326132)) = box12112_14_gram210_run0 := by decide +kernel

private def box12112_14_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram210_run0.bind (run row12112Orientation.signs 17 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031))).map Grid.toRows)
private def box12112_14_gram210_run32 : Option (Grid 12) := box12112_14_gram210_run32Rows.map Grid.ofRows
private theorem box12112_14_gram210_run32_eq : (box12112_14_gram210_run0.bind (run row12112Orientation.signs 17 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031)) = box12112_14_gram210_run32 := by decide +kernel

private theorem box12112_14_gram210_run : box12112_14_gram206_right.bind (run row12112Orientation.signs 49 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031431076b3b263726343b2b3724251403154bab563b26343b2b372425154ba76b3b563b263b372b263b3727283b263b3727285753272857563b263516365326132) = box12112_14_gram210_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031431076b3b263726343b2b3724251403154bab563b26343b2b372425154ba76b3b563b263b372b263b3727283b263b3727285753272857563b263516365326132 box12112_14_gram210_run0_eq (box12112_14_gram210_run32_eq)

def box12112_14_gram210 : Tree 12 := .close 49 0xb231b1a4a154b263b45343b2b372b4324251431054bab563b2637263b372b4324031431076b3b263726343b2b3724251403154bab563b26343b2b372425154ba76b3b563b263b372b263b3727283b263b3727285753272857563b263516365326132
private theorem box12112_14_gram210_checked : box12112_14_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram210_run (by decide +kernel)

def box12112_14_gram206 : Tree 12 := .split 5 0x42107683728351322130 3 6 (3140040204500) box12112_14_gram207 box12112_14_gram210
private theorem box12112_14_gram206_checked : box12112_14_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram206_run box12112_14_gram206_left_eq box12112_14_gram206_right_eq box12112_14_gram207_checked box12112_14_gram210_checked

private def box12112_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram205_right.bind (run row12112Orientation.signs 19 0x72857532728575327285753272857532728550327521728372635063b1626132513260322130))).map Grid.toRows)
private def box12112_14_gram211_run0 : Option (Grid 12) := box12112_14_gram211_run0Rows.map Grid.ofRows
private theorem box12112_14_gram211_run0_eq : (box12112_14_gram205_right.bind (run row12112Orientation.signs 19 0x72857532728575327285753272857532728550327521728372635063b1626132513260322130)) = box12112_14_gram211_run0 := by decide +kernel

private theorem box12112_14_gram211_run : box12112_14_gram205_right.bind (run row12112Orientation.signs 19 0x72857532728575327285753272857532728550327521728372635063b1626132513260322130) = box12112_14_gram211_run0 :=
  box12112_14_gram211_run0_eq

private def box12112_14_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram211_run0 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram211_left : Option (Grid 12) := box12112_14_gram211_leftRows.map Grid.ofRows
private theorem box12112_14_gram211_left_eq : splitChild? row12112Orientation.signs box12112_14_gram211_run0 0 0 3 6 (3140040204500) false = box12112_14_gram211_left := by decide +kernel

private def box12112_14_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram211_run0 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram211_right : Option (Grid 12) := box12112_14_gram211_rightRows.map Grid.ofRows
private theorem box12112_14_gram211_right_eq : splitChild? row12112Orientation.signs box12112_14_gram211_run0 0 0 3 6 (3140040204500) true = box12112_14_gram211_right := by decide +kernel

private def box12112_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram211_left.bind (run row12112Orientation.signs 3 0x936265329271))).map Grid.toRows)
private def box12112_14_gram212_run0 : Option (Grid 12) := box12112_14_gram212_run0Rows.map Grid.ofRows
private theorem box12112_14_gram212_run0_eq : (box12112_14_gram211_left.bind (run row12112Orientation.signs 3 0x936265329271)) = box12112_14_gram212_run0 := by decide +kernel

private theorem box12112_14_gram212_run : box12112_14_gram211_left.bind (run row12112Orientation.signs 3 0x936265329271) = box12112_14_gram212_run0 :=
  box12112_14_gram212_run0_eq

private def box12112_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram212_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram212_left : Option (Grid 12) := box12112_14_gram212_leftRows.map Grid.ofRows
private theorem box12112_14_gram212_left_eq : splitChild? row12112Orientation.signs box12112_14_gram212_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram212_left := by decide +kernel

private def box12112_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram212_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram212_right : Option (Grid 12) := box12112_14_gram212_rightRows.map Grid.ofRows
private theorem box12112_14_gram212_right_eq : splitChild? row12112Orientation.signs box12112_14_gram212_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram212_right := by decide +kernel

private def box12112_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram212_left.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263b063b372b172a721b321b1a5b563b263b372713270327285b263b3727532b263b3727285b2637532a051b387a2857285a19472839183b8635082805286328132))).map Grid.toRows)
private def box12112_14_gram213_run0 : Option (Grid 12) := box12112_14_gram213_run0Rows.map Grid.ofRows
private theorem box12112_14_gram213_run0_eq : (box12112_14_gram212_left.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263b063b372b172a721b321b1a5b563b263b372713270327285b263b3727532b263b3727285b2637532a051b387a2857285a19472839183b8635082805286328132)) = box12112_14_gram213_run0 := by decide +kernel

private def box12112_14_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram213_run0.bind (run row12112Orientation.signs 15 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263))).map Grid.toRows)
private def box12112_14_gram213_run32 : Option (Grid 12) := box12112_14_gram213_run32Rows.map Grid.ofRows
private theorem box12112_14_gram213_run32_eq : (box12112_14_gram213_run0.bind (run row12112Orientation.signs 15 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263)) = box12112_14_gram213_run32 := by decide +kernel

private theorem box12112_14_gram213_run : box12112_14_gram212_left.bind (run row12112Orientation.signs 47 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263b063b372b172a721b321b1a5b563b263b372713270327285b263b3727532b263b3727285b2637532a051b387a2857285a19472839183b8635082805286328132) = box12112_14_gram213_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263b063b372b172a721b321b1a5b563b263b372713270327285b263b3727532b263b3727285b2637532a051b387a2857285a19472839183b8635082805286328132 box12112_14_gram213_run0_eq (box12112_14_gram213_run32_eq)

def box12112_14_gram213 : Tree 12 := .close 47 0xba32a2b1a251a321a15051baa3b8a0b8a3b7a0b7a8b5b1a5b873b563b263b063b372b172a721b321b1a5b563b263b372713270327285b263b3727532b263b3727285b2637532a051b387a2857285a19472839183b8635082805286328132
private theorem box12112_14_gram213_checked : box12112_14_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram213_run (by decide +kernel)

private def box12112_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram212_right.bind (run row12112Orientation.signs 20 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132))).map Grid.toRows)
private def box12112_14_gram214_run0 : Option (Grid 12) := box12112_14_gram214_run0Rows.map Grid.ofRows
private theorem box12112_14_gram214_run0_eq : (box12112_14_gram212_right.bind (run row12112Orientation.signs 20 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132)) = box12112_14_gram214_run0 := by decide +kernel

private theorem box12112_14_gram214_run : box12112_14_gram212_right.bind (run row12112Orientation.signs 20 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132) = box12112_14_gram214_run0 :=
  box12112_14_gram214_run0_eq

def box12112_14_gram214 : Tree 12 := .close 20 0xb1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132
private theorem box12112_14_gram214_checked : box12112_14_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram214_run (by decide +kernel)

def box12112_14_gram212 : Tree 12 := .split 3 0x936265329271 2 8 (-148617386513094) box12112_14_gram213 box12112_14_gram214
private theorem box12112_14_gram212_checked : box12112_14_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram212_run box12112_14_gram212_left_eq box12112_14_gram212_right_eq box12112_14_gram213_checked box12112_14_gram214_checked

private def box12112_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram211_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_14_gram215_run0 : Option (Grid 12) := box12112_14_gram215_run0Rows.map Grid.ofRows
private theorem box12112_14_gram215_run0_eq : (box12112_14_gram211_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_14_gram215_run0 := by decide +kernel

private theorem box12112_14_gram215_run : box12112_14_gram211_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_14_gram215_run0 :=
  box12112_14_gram215_run0_eq

private def box12112_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram215_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram215_left : Option (Grid 12) := box12112_14_gram215_leftRows.map Grid.ofRows
private theorem box12112_14_gram215_left_eq : splitChild? row12112Orientation.signs box12112_14_gram215_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram215_left := by decide +kernel

private def box12112_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram215_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram215_right : Option (Grid 12) := box12112_14_gram215_rightRows.map Grid.ofRows
private theorem box12112_14_gram215_right_eq : splitChild? row12112Orientation.signs box12112_14_gram215_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram215_right := by decide +kernel

private def box12112_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram215_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_14_gram216_run0 : Option (Grid 12) := box12112_14_gram216_run0Rows.map Grid.ofRows
private theorem box12112_14_gram216_run0_eq : (box12112_14_gram215_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132)) = box12112_14_gram216_run0 := by decide +kernel

private theorem box12112_14_gram216_run : box12112_14_gram215_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132) = box12112_14_gram216_run0 :=
  box12112_14_gram216_run0_eq

def box12112_14_gram216 : Tree 12 := .close 11 0xa052a2b1a051502151bab1a5a1949183b563b1328132
private theorem box12112_14_gram216_checked : box12112_14_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram215_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram216_run (by decide +kernel)

private def box12112_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram215_right.bind (run row12112Orientation.signs 24 0x21838173217381b271b2b872713272b1b1a5b563b263b372a1527132a2b1b1a5a19472839183b873b563b263b1328132))).map Grid.toRows)
private def box12112_14_gram217_run0 : Option (Grid 12) := box12112_14_gram217_run0Rows.map Grid.ofRows
private theorem box12112_14_gram217_run0_eq : (box12112_14_gram215_right.bind (run row12112Orientation.signs 24 0x21838173217381b271b2b872713272b1b1a5b563b263b372a1527132a2b1b1a5a19472839183b873b563b263b1328132)) = box12112_14_gram217_run0 := by decide +kernel

private theorem box12112_14_gram217_run : box12112_14_gram215_right.bind (run row12112Orientation.signs 24 0x21838173217381b271b2b872713272b1b1a5b563b263b372a1527132a2b1b1a5a19472839183b873b563b263b1328132) = box12112_14_gram217_run0 :=
  box12112_14_gram217_run0_eq

def box12112_14_gram217 : Tree 12 := .close 24 0x21838173217381b271b2b872713272b1b1a5b563b263b372a1527132a2b1b1a5a19472839183b873b563b263b1328132
private theorem box12112_14_gram217_checked : box12112_14_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram217_run (by decide +kernel)

def box12112_14_gram215 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-148617386513094) box12112_14_gram216 box12112_14_gram217
private theorem box12112_14_gram215_checked : box12112_14_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram215_run box12112_14_gram215_left_eq box12112_14_gram215_right_eq box12112_14_gram216_checked box12112_14_gram217_checked

def box12112_14_gram211 : Tree 12 := .split 19 0x72857532728575327285753272857532728550327521728372635063b1626132513260322130 3 6 (3140040204500) box12112_14_gram212 box12112_14_gram215
private theorem box12112_14_gram211_checked : box12112_14_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram211_run box12112_14_gram211_left_eq box12112_14_gram211_right_eq box12112_14_gram212_checked box12112_14_gram215_checked

def box12112_14_gram205 : Tree 12 := .split 1 0xa285 2 3 (35287065292926) box12112_14_gram206 box12112_14_gram211
private theorem box12112_14_gram205_checked : box12112_14_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram205_run box12112_14_gram205_left_eq box12112_14_gram205_right_eq box12112_14_gram206_checked box12112_14_gram211_checked

private def box12112_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram204_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3726532538676b3b2637263b37276b3b2637263b37276b3b263b372b263b3726532b173b263b3725386728372638163863276838652))).map Grid.toRows)
private def box12112_14_gram218_run0 : Option (Grid 12) := box12112_14_gram218_run0Rows.map Grid.ofRows
private theorem box12112_14_gram218_run0_eq : (box12112_14_gram204_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3726532538676b3b2637263b37276b3b2637263b37276b3b263b372b263b3726532b173b263b3725386728372638163863276838652)) = box12112_14_gram218_run0 := by decide +kernel

private def box12112_14_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram218_run0.bind (run row12112Orientation.signs 19 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b263))).map Grid.toRows)
private def box12112_14_gram218_run32 : Option (Grid 12) := box12112_14_gram218_run32Rows.map Grid.ofRows
private theorem box12112_14_gram218_run32_eq : (box12112_14_gram218_run0.bind (run row12112Orientation.signs 19 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b263)) = box12112_14_gram218_run32 := by decide +kernel

private theorem box12112_14_gram218_run : box12112_14_gram204_right.bind (run row12112Orientation.signs 51 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3726532538676b3b2637263b37276b3b2637263b37276b3b263b372b263b3726532b173b263b3725386728372638163863276838652) = box12112_14_gram218_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3726532538676b3b2637263b37276b3b2637263b37276b3b263b372b263b3726532b173b263b3725386728372638163863276838652 box12112_14_gram218_run0_eq (box12112_14_gram218_run32_eq)

private def box12112_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram218_run32 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram218_left : Option (Grid 12) := box12112_14_gram218_leftRows.map Grid.ofRows
private theorem box12112_14_gram218_left_eq : splitChild? row12112Orientation.signs box12112_14_gram218_run32 0 0 2 3 (35287065292926) false = box12112_14_gram218_left := by decide +kernel

private def box12112_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram218_run32 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram218_right : Option (Grid 12) := box12112_14_gram218_rightRows.map Grid.ofRows
private theorem box12112_14_gram218_right_eq : splitChild? row12112Orientation.signs box12112_14_gram218_run32 0 0 2 3 (35287065292926) true = box12112_14_gram218_right := by decide +kernel

private def box12112_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram218_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5b873b56351635132b3875386a653b83286326532b132813261322130))).map Grid.toRows)
private def box12112_14_gram219_run0 : Option (Grid 12) := box12112_14_gram219_run0Rows.map Grid.ofRows
private theorem box12112_14_gram219_run0_eq : (box12112_14_gram218_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5b873b56351635132b3875386a653b83286326532b132813261322130)) = box12112_14_gram219_run0 := by decide +kernel

private theorem box12112_14_gram219_run : box12112_14_gram218_left.bind (run row12112Orientation.signs 19 0x51baa1b8a186a8b5b1a5b873b56351635132b3875386a653b83286326532b132813261322130) = box12112_14_gram219_run0 :=
  box12112_14_gram219_run0_eq

def box12112_14_gram219 : Tree 12 := .close 19 0x51baa1b8a186a8b5b1a5b873b56351635132b3875386a653b83286326532b132813261322130
private theorem box12112_14_gram219_checked : box12112_14_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram219_run (by decide +kernel)

private def box12112_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram218_right.bind (run row12112Orientation.signs 17 0x82b686b382b3b873b273b263b372b321b1a57283b563b263b372a152653251322130))).map Grid.toRows)
private def box12112_14_gram220_run0 : Option (Grid 12) := box12112_14_gram220_run0Rows.map Grid.ofRows
private theorem box12112_14_gram220_run0_eq : (box12112_14_gram218_right.bind (run row12112Orientation.signs 17 0x82b686b382b3b873b273b263b372b321b1a57283b563b263b372a152653251322130)) = box12112_14_gram220_run0 := by decide +kernel

private theorem box12112_14_gram220_run : box12112_14_gram218_right.bind (run row12112Orientation.signs 17 0x82b686b382b3b873b273b263b372b321b1a57283b563b263b372a152653251322130) = box12112_14_gram220_run0 :=
  box12112_14_gram220_run0_eq

def box12112_14_gram220 : Tree 12 := .close 17 0x82b686b382b3b873b273b263b372b321b1a57283b563b263b372a152653251322130
private theorem box12112_14_gram220_checked : box12112_14_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram220_run (by decide +kernel)

def box12112_14_gram218 : Tree 12 := .split 51 0xa2b8a8b5b873b563b2637263b372b832a28576b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b3726532538676b3b2637263b37276b3b2637263b37276b3b263b372b263b3726532b173b263b3725386728372638163863276838652 2 3 (35287065292926) box12112_14_gram219 box12112_14_gram220
private theorem box12112_14_gram218_checked : box12112_14_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram218_run box12112_14_gram218_left_eq box12112_14_gram218_right_eq box12112_14_gram219_checked box12112_14_gram220_checked

def box12112_14_gram204 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-137029133327611) box12112_14_gram205 box12112_14_gram218
theorem box12112_14_gram204_checked : box12112_14_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram174_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram204_run box12112_14_gram204_left_eq box12112_14_gram204_right_eq box12112_14_gram205_checked box12112_14_gram218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
