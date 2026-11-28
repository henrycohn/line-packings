module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram513_right.bind (run row12112Orientation.signs 19 0x2130421032102130321021303210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_12_gram563_run0 : Option (Grid 12) := box12112_12_gram563_run0Rows.map Grid.ofRows
private theorem box12112_12_gram563_run0_eq : (box12112_12_gram513_right.bind (run row12112Orientation.signs 19 0x2130421032102130321021303210213032102130321021303210213061203210425372302130)) = box12112_12_gram563_run0 := by decide +kernel

private theorem box12112_12_gram563_run : box12112_12_gram513_right.bind (run row12112Orientation.signs 19 0x2130421032102130321021303210213032102130321021303210213061203210425372302130) = box12112_12_gram563_run0 :=
  box12112_12_gram563_run0_eq

private def box12112_12_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram563_run0 0 0 3 6 (62262754689195) false).map Grid.toRows)
private def box12112_12_gram563_left : Option (Grid 12) := box12112_12_gram563_leftRows.map Grid.ofRows
private theorem box12112_12_gram563_left_eq : splitChild? row12112Orientation.signs box12112_12_gram563_run0 0 0 3 6 (62262754689195) false = box12112_12_gram563_left := by decide +kernel

private def box12112_12_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram563_run0 0 0 3 6 (62262754689195) true).map Grid.toRows)
private def box12112_12_gram563_right : Option (Grid 12) := box12112_12_gram563_rightRows.map Grid.ofRows
private theorem box12112_12_gram563_right_eq : splitChild? row12112Orientation.signs box12112_12_gram563_run0 0 0 3 6 (62262754689195) true = box12112_12_gram563_right := by decide +kernel

private def box12112_12_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram563_left.bind (run row12112Orientation.signs 6 0x513251205062865265326032))).map Grid.toRows)
private def box12112_12_gram564_run0 : Option (Grid 12) := box12112_12_gram564_run0Rows.map Grid.ofRows
private theorem box12112_12_gram564_run0_eq : (box12112_12_gram563_left.bind (run row12112Orientation.signs 6 0x513251205062865265326032)) = box12112_12_gram564_run0 := by decide +kernel

private theorem box12112_12_gram564_run : box12112_12_gram563_left.bind (run row12112Orientation.signs 6 0x513251205062865265326032) = box12112_12_gram564_run0 :=
  box12112_12_gram564_run0_eq

private def box12112_12_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram564_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram564_left : Option (Grid 12) := box12112_12_gram564_leftRows.map Grid.ofRows
private theorem box12112_12_gram564_left_eq : splitChild? row12112Orientation.signs box12112_12_gram564_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram564_left := by decide +kernel

private def box12112_12_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram564_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram564_right : Option (Grid 12) := box12112_12_gram564_rightRows.map Grid.ofRows
private theorem box12112_12_gram564_right_eq : splitChild? row12112Orientation.signs box12112_12_gram564_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram564_right := by decide +kernel

private def box12112_12_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram564_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_12_gram565_run0 : Option (Grid 12) := box12112_12_gram565_run0Rows.map Grid.ofRows
private theorem box12112_12_gram565_run0_eq : (box12112_12_gram564_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_12_gram565_run0 := by decide +kernel

private theorem box12112_12_gram565_run : box12112_12_gram564_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_12_gram565_run0 :=
  box12112_12_gram565_run0_eq

private def box12112_12_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram565_run0 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram565_left : Option (Grid 12) := box12112_12_gram565_leftRows.map Grid.ofRows
private theorem box12112_12_gram565_left_eq : splitChild? row12112Orientation.signs box12112_12_gram565_run0 0 0 3 6 (38275011048465) false = box12112_12_gram565_left := by decide +kernel

private def box12112_12_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram565_run0 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram565_right : Option (Grid 12) := box12112_12_gram565_rightRows.map Grid.ofRows
private theorem box12112_12_gram565_right_eq : splitChild? row12112Orientation.signs box12112_12_gram565_run0 0 0 3 6 (38275011048465) true = box12112_12_gram565_right := by decide +kernel

private def box12112_12_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram565_left.bind (run row12112Orientation.signs 3 0xb162b2636130))).map Grid.toRows)
private def box12112_12_gram566_run0 : Option (Grid 12) := box12112_12_gram566_run0Rows.map Grid.ofRows
private theorem box12112_12_gram566_run0_eq : (box12112_12_gram565_left.bind (run row12112Orientation.signs 3 0xb162b2636130)) = box12112_12_gram566_run0 := by decide +kernel

private theorem box12112_12_gram566_run : box12112_12_gram565_left.bind (run row12112Orientation.signs 3 0xb162b2636130) = box12112_12_gram566_run0 :=
  box12112_12_gram566_run0_eq

private def box12112_12_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram566_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram566_left : Option (Grid 12) := box12112_12_gram566_leftRows.map Grid.ofRows
private theorem box12112_12_gram566_left_eq : splitChild? row12112Orientation.signs box12112_12_gram566_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram566_left := by decide +kernel

private def box12112_12_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram566_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram566_right : Option (Grid 12) := box12112_12_gram566_rightRows.map Grid.ofRows
private theorem box12112_12_gram566_right_eq : splitChild? row12112Orientation.signs box12112_12_gram566_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram566_right := by decide +kernel

private def box12112_12_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram566_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_12_gram567_run0 : Option (Grid 12) := box12112_12_gram567_run0Rows.map Grid.ofRows
private theorem box12112_12_gram567_run0_eq : (box12112_12_gram566_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_12_gram567_run0 := by decide +kernel

private theorem box12112_12_gram567_run : box12112_12_gram566_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_12_gram567_run0 :=
  box12112_12_gram567_run0_eq

private def box12112_12_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram567_run0 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram567_left : Option (Grid 12) := box12112_12_gram567_leftRows.map Grid.ofRows
private theorem box12112_12_gram567_left_eq : splitChild? row12112Orientation.signs box12112_12_gram567_run0 0 0 3 6 (26281139228100) false = box12112_12_gram567_left := by decide +kernel

private def box12112_12_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram567_run0 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram567_right : Option (Grid 12) := box12112_12_gram567_rightRows.map Grid.ofRows
private theorem box12112_12_gram567_right_eq : splitChild? row12112Orientation.signs box12112_12_gram567_run0 0 0 3 6 (26281139228100) true = box12112_12_gram567_right := by decide +kernel

private def box12112_12_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram567_left.bind (run row12112Orientation.signs 18 0x806386907683806390718690706390717683918370639362906286327632653261326032))).map Grid.toRows)
private def box12112_12_gram568_run0 : Option (Grid 12) := box12112_12_gram568_run0Rows.map Grid.ofRows
private theorem box12112_12_gram568_run0_eq : (box12112_12_gram567_left.bind (run row12112Orientation.signs 18 0x806386907683806390718690706390717683918370639362906286327632653261326032)) = box12112_12_gram568_run0 := by decide +kernel

private theorem box12112_12_gram568_run : box12112_12_gram567_left.bind (run row12112Orientation.signs 18 0x806386907683806390718690706390717683918370639362906286327632653261326032) = box12112_12_gram568_run0 :=
  box12112_12_gram568_run0_eq

private def box12112_12_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram568_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram568_left : Option (Grid 12) := box12112_12_gram568_leftRows.map Grid.ofRows
private theorem box12112_12_gram568_left_eq : splitChild? row12112Orientation.signs box12112_12_gram568_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram568_left := by decide +kernel

private def box12112_12_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram568_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram568_right : Option (Grid 12) := box12112_12_gram568_rightRows.map Grid.ofRows
private theorem box12112_12_gram568_right_eq : splitChild? row12112Orientation.signs box12112_12_gram568_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram568_right := by decide +kernel

private def box12112_12_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram568_left.bind (run row12112Orientation.signs 18 0x604343626491439161988193918381638692938293629271928672839183863281328690))).map Grid.toRows)
private def box12112_12_gram569_run0 : Option (Grid 12) := box12112_12_gram569_run0Rows.map Grid.ofRows
private theorem box12112_12_gram569_run0_eq : (box12112_12_gram568_left.bind (run row12112Orientation.signs 18 0x604343626491439161988193918381638692938293629271928672839183863281328690)) = box12112_12_gram569_run0 := by decide +kernel

private theorem box12112_12_gram569_run : box12112_12_gram568_left.bind (run row12112Orientation.signs 18 0x604343626491439161988193918381638692938293629271928672839183863281328690) = box12112_12_gram569_run0 :=
  box12112_12_gram569_run0_eq

def box12112_12_gram569 : Tree 12 := .close 18 0x604343626491439161988193918381638692938293629271928672839183863281328690
private theorem box12112_12_gram569_checked : box12112_12_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram568_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram569_run (by decide +kernel)

private def box12112_12_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram568_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b2635182b3728132a19491838173b263b3727132728372636582538286328132))).map Grid.toRows)
private def box12112_12_gram570_run0 : Option (Grid 12) := box12112_12_gram570_run0Rows.map Grid.ofRows
private theorem box12112_12_gram570_run0_eq : (box12112_12_gram568_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b2635182b3728132a19491838173b263b3727132728372636582538286328132)) = box12112_12_gram570_run0 := by decide +kernel

private def box12112_12_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram570_run0.bind (run row12112Orientation.signs 2 0xa1b2b1a2))).map Grid.toRows)
private def box12112_12_gram570_run32 : Option (Grid 12) := box12112_12_gram570_run32Rows.map Grid.ofRows
private theorem box12112_12_gram570_run32_eq : (box12112_12_gram570_run0.bind (run row12112Orientation.signs 2 0xa1b2b1a2)) = box12112_12_gram570_run32 := by decide +kernel

private theorem box12112_12_gram570_run : box12112_12_gram568_right.bind (run row12112Orientation.signs 34 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b2635182b3728132a19491838173b263b3727132728372636582538286328132) = box12112_12_gram570_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b2635182b3728132a19491838173b263b3727132728372636582538286328132 box12112_12_gram570_run0_eq (box12112_12_gram570_run32_eq)

def box12112_12_gram570 : Tree 12 := .close 34 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b2635182b3728132a19491838173b263b3727132728372636582538286328132
private theorem box12112_12_gram570_checked : box12112_12_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram570_run (by decide +kernel)

def box12112_12_gram568 : Tree 12 := .split 18 0x806386907683806390718690706390717683918370639362906286327632653261326032 2 8 (-101493843031803) box12112_12_gram569 box12112_12_gram570
private theorem box12112_12_gram568_checked : box12112_12_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram567_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram568_run box12112_12_gram568_left_eq box12112_12_gram568_right_eq box12112_12_gram569_checked box12112_12_gram570_checked

private def box12112_12_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram567_right.bind (run row12112Orientation.signs 29 0x72638063869076838063869080638690806386908063869080638690806386908063869080638690907170637683918393629062653261326032))).map Grid.toRows)
private def box12112_12_gram571_run0 : Option (Grid 12) := box12112_12_gram571_run0Rows.map Grid.ofRows
private theorem box12112_12_gram571_run0_eq : (box12112_12_gram567_right.bind (run row12112Orientation.signs 29 0x72638063869076838063869080638690806386908063869080638690806386908063869080638690907170637683918393629062653261326032)) = box12112_12_gram571_run0 := by decide +kernel

private theorem box12112_12_gram571_run : box12112_12_gram567_right.bind (run row12112Orientation.signs 29 0x72638063869076838063869080638690806386908063869080638690806386908063869080638690907170637683918393629062653261326032) = box12112_12_gram571_run0 :=
  box12112_12_gram571_run0_eq

private def box12112_12_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram571_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram571_left : Option (Grid 12) := box12112_12_gram571_leftRows.map Grid.ofRows
private theorem box12112_12_gram571_left_eq : splitChild? row12112Orientation.signs box12112_12_gram571_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram571_left := by decide +kernel

private def box12112_12_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram571_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram571_right : Option (Grid 12) := box12112_12_gram571_rightRows.map Grid.ofRows
private theorem box12112_12_gram571_right_eq : splitChild? row12112Orientation.signs box12112_12_gram571_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram571_right := by decide +kernel

private def box12112_12_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram571_left.bind (run row12112Orientation.signs 32 0xb142b4324261326143216430423042969286b376619476834063b1724031432186906430421080639062439190714031869092869183b263806370639362906243919271907186909286b376768372839183806393628632813292718690))).map Grid.toRows)
private def box12112_12_gram572_run0 : Option (Grid 12) := box12112_12_gram572_run0Rows.map Grid.ofRows
private theorem box12112_12_gram572_run0_eq : (box12112_12_gram571_left.bind (run row12112Orientation.signs 32 0xb142b4324261326143216430423042969286b376619476834063b1724031432186906430421080639062439190714031869092869183b263806370639362906243919271907186909286b376768372839183806393628632813292718690)) = box12112_12_gram572_run0 := by decide +kernel

private def box12112_12_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram572_run0.bind (run row12112Orientation.signs 15 0xb142b4324261326143216430423042969286b376619476834063b1724031))).map Grid.toRows)
private def box12112_12_gram572_run32 : Option (Grid 12) := box12112_12_gram572_run32Rows.map Grid.ofRows
private theorem box12112_12_gram572_run32_eq : (box12112_12_gram572_run0.bind (run row12112Orientation.signs 15 0xb142b4324261326143216430423042969286b376619476834063b1724031)) = box12112_12_gram572_run32 := by decide +kernel

private theorem box12112_12_gram572_run : box12112_12_gram571_left.bind (run row12112Orientation.signs 47 0xb142b4324261326143216430423042969286b376619476834063b1724031432186906430421080639062439190714031869092869183b263806370639362906243919271907186909286b376768372839183806393628632813292718690) = box12112_12_gram572_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb142b4324261326143216430423042969286b376619476834063b1724031432186906430421080639062439190714031869092869183b263806370639362906243919271907186909286b376768372839183806393628632813292718690 box12112_12_gram572_run0_eq (box12112_12_gram572_run32_eq)

def box12112_12_gram572 : Tree 12 := .close 47 0xb142b4324261326143216430423042969286b376619476834063b1724031432186906430421080639062439190714031869092869183b263806370639362906243919271907186909286b376768372839183806393628632813292718690
private theorem box12112_12_gram572_checked : box12112_12_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram571_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram572_run (by decide +kernel)

private def box12112_12_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram571_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a1947183b26391825182b37281328130b276768372838063658253828632))).map Grid.toRows)
private def box12112_12_gram573_run0 : Option (Grid 12) := box12112_12_gram573_run0Rows.map Grid.ofRows
private theorem box12112_12_gram573_run0_eq : (box12112_12_gram571_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a1947183b26391825182b37281328130b276768372838063658253828632)) = box12112_12_gram573_run0 := by decide +kernel

private def box12112_12_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram573_run0.bind (run row12112Orientation.signs 1 0xa1b2))).map Grid.toRows)
private def box12112_12_gram573_run32 : Option (Grid 12) := box12112_12_gram573_run32Rows.map Grid.ofRows
private theorem box12112_12_gram573_run32_eq : (box12112_12_gram573_run0.bind (run row12112Orientation.signs 1 0xa1b2)) = box12112_12_gram573_run32 := by decide +kernel

private theorem box12112_12_gram573_run : box12112_12_gram571_right.bind (run row12112Orientation.signs 33 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a1947183b26391825182b37281328130b276768372838063658253828632) = box12112_12_gram573_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a1947183b26391825182b37281328130b276768372838063658253828632 box12112_12_gram573_run0_eq (box12112_12_gram573_run32_eq)

def box12112_12_gram573 : Tree 12 := .close 33 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a1947183b26391825182b37281328130b276768372838063658253828632
private theorem box12112_12_gram573_checked : box12112_12_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram573_run (by decide +kernel)

def box12112_12_gram571 : Tree 12 := .split 29 0x72638063869076838063869080638690806386908063869080638690806386908063869080638690907170637683918393629062653261326032 2 8 (-101493843031803) box12112_12_gram572 box12112_12_gram573
private theorem box12112_12_gram571_checked : box12112_12_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram567_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram571_run box12112_12_gram571_left_eq box12112_12_gram571_right_eq box12112_12_gram572_checked box12112_12_gram573_checked

def box12112_12_gram567 : Tree 12 := .split 3 0x927172838132 3 6 (26281139228100) box12112_12_gram568 box12112_12_gram571
private theorem box12112_12_gram567_checked : box12112_12_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram566_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram567_run box12112_12_gram567_left_eq box12112_12_gram567_right_eq box12112_12_gram568_checked box12112_12_gram571_checked

private def box12112_12_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram566_right.bind (run row12112Orientation.signs 32 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b37286328673b263b372a05276324285728353829182508281328032))).map Grid.toRows)
private def box12112_12_gram574_run0 : Option (Grid 12) := box12112_12_gram574_run0Rows.map Grid.ofRows
private theorem box12112_12_gram574_run0_eq : (box12112_12_gram566_right.bind (run row12112Orientation.signs 32 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b37286328673b263b372a05276324285728353829182508281328032)) = box12112_12_gram574_run0 := by decide +kernel

private def box12112_12_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram574_run0.bind (run row12112Orientation.signs 17 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_12_gram574_run32 : Option (Grid 12) := box12112_12_gram574_run32Rows.map Grid.ofRows
private theorem box12112_12_gram574_run32_eq : (box12112_12_gram574_run0.bind (run row12112Orientation.signs 17 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873)) = box12112_12_gram574_run32 := by decide +kernel

private theorem box12112_12_gram574_run : box12112_12_gram566_right.bind (run row12112Orientation.signs 49 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b37286328673b263b372a05276324285728353829182508281328032) = box12112_12_gram574_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b37286328673b263b372a05276324285728353829182508281328032 box12112_12_gram574_run0_eq (box12112_12_gram574_run32_eq)

private def box12112_12_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram574_run32 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram574_left : Option (Grid 12) := box12112_12_gram574_leftRows.map Grid.ofRows
private theorem box12112_12_gram574_left_eq : splitChild? row12112Orientation.signs box12112_12_gram574_run32 0 0 3 6 (26281139228100) false = box12112_12_gram574_left := by decide +kernel

private def box12112_12_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram574_run32 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram574_right : Option (Grid 12) := box12112_12_gram574_rightRows.map Grid.ofRows
private theorem box12112_12_gram574_right_eq : splitChild? row12112Orientation.signs box12112_12_gram574_run32 0 0 3 6 (26281139228100) true = box12112_12_gram574_right := by decide +kernel

private def box12112_12_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram574_left.bind (run row12112Orientation.signs 12 0x61946480403143b2b387b873b863b263b387b86361326032))).map Grid.toRows)
private def box12112_12_gram575_run0 : Option (Grid 12) := box12112_12_gram575_run0Rows.map Grid.ofRows
private theorem box12112_12_gram575_run0_eq : (box12112_12_gram574_left.bind (run row12112Orientation.signs 12 0x61946480403143b2b387b873b863b263b387b86361326032)) = box12112_12_gram575_run0 := by decide +kernel

private theorem box12112_12_gram575_run : box12112_12_gram574_left.bind (run row12112Orientation.signs 12 0x61946480403143b2b387b873b863b263b387b86361326032) = box12112_12_gram575_run0 :=
  box12112_12_gram575_run0_eq

def box12112_12_gram575 : Tree 12 := .close 12 0x61946480403143b2b387b873b863b263b387b86361326032
private theorem box12112_12_gram575_checked : box12112_12_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram574_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram575_run (by decide +kernel)

private def box12112_12_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram574_right.bind (run row12112Orientation.signs 32 0x51a4a1525461a251512050baa2b8a0b8a8b5a194b873b863b563b263b063916265329271b38753869286a086a8b57183b873b863b5638063a6538632653261326032))).map Grid.toRows)
private def box12112_12_gram576_run0 : Option (Grid 12) := box12112_12_gram576_run0Rows.map Grid.ofRows
private theorem box12112_12_gram576_run0_eq : (box12112_12_gram574_right.bind (run row12112Orientation.signs 32 0x51a4a1525461a251512050baa2b8a0b8a8b5a194b873b863b563b263b063916265329271b38753869286a086a8b57183b873b863b5638063a6538632653261326032)) = box12112_12_gram576_run0 := by decide +kernel

private def box12112_12_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram576_run0.bind (run row12112Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12112_12_gram576_run32 : Option (Grid 12) := box12112_12_gram576_run32Rows.map Grid.ofRows
private theorem box12112_12_gram576_run32_eq : (box12112_12_gram576_run0.bind (run row12112Orientation.signs 1 0x51a4)) = box12112_12_gram576_run32 := by decide +kernel

private theorem box12112_12_gram576_run : box12112_12_gram574_right.bind (run row12112Orientation.signs 33 0x51a4a1525461a251512050baa2b8a0b8a8b5a194b873b863b563b263b063916265329271b38753869286a086a8b57183b873b863b5638063a6538632653261326032) = box12112_12_gram576_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51a4a1525461a251512050baa2b8a0b8a8b5a194b873b863b563b263b063916265329271b38753869286a086a8b57183b873b863b5638063a6538632653261326032 box12112_12_gram576_run0_eq (box12112_12_gram576_run32_eq)

def box12112_12_gram576 : Tree 12 := .close 33 0x51a4a1525461a251512050baa2b8a0b8a8b5a194b873b863b563b263b063916265329271b38753869286a086a8b57183b873b863b5638063a6538632653261326032
private theorem box12112_12_gram576_checked : box12112_12_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram576_run (by decide +kernel)

def box12112_12_gram574 : Tree 12 := .split 49 0xb387a3b6b873b832b387b873b263b832b387b873b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b37286328673b263b372a05276324285728353829182508281328032 3 6 (26281139228100) box12112_12_gram575 box12112_12_gram576
private theorem box12112_12_gram574_checked : box12112_12_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram566_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram574_run box12112_12_gram574_left_eq box12112_12_gram574_right_eq box12112_12_gram575_checked box12112_12_gram576_checked

def box12112_12_gram566 : Tree 12 := .split 3 0xb162b2636130 2 8 (-89861023753828) box12112_12_gram567 box12112_12_gram574
private theorem box12112_12_gram566_checked : box12112_12_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram565_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram566_run box12112_12_gram566_left_eq box12112_12_gram566_right_eq box12112_12_gram567_checked box12112_12_gram574_checked

private def box12112_12_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram565_right.bind (run row12112Orientation.signs 7 0xb160b2639163b063936261326130))).map Grid.toRows)
private def box12112_12_gram577_run0 : Option (Grid 12) := box12112_12_gram577_run0Rows.map Grid.ofRows
private theorem box12112_12_gram577_run0_eq : (box12112_12_gram565_right.bind (run row12112Orientation.signs 7 0xb160b2639163b063936261326130)) = box12112_12_gram577_run0 := by decide +kernel

private theorem box12112_12_gram577_run : box12112_12_gram565_right.bind (run row12112Orientation.signs 7 0xb160b2639163b063936261326130) = box12112_12_gram577_run0 :=
  box12112_12_gram577_run0_eq

private def box12112_12_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram577_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram577_left : Option (Grid 12) := box12112_12_gram577_leftRows.map Grid.ofRows
private theorem box12112_12_gram577_left_eq : splitChild? row12112Orientation.signs box12112_12_gram577_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram577_left := by decide +kernel

private def box12112_12_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram577_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram577_right : Option (Grid 12) := box12112_12_gram577_rightRows.map Grid.ofRows
private theorem box12112_12_gram577_right_eq : splitChild? row12112Orientation.signs box12112_12_gram577_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram577_right := by decide +kernel

private theorem box12112_12_gram578_run : box12112_12_gram577_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram577_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram577_left

private def box12112_12_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram577_left 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram578_left : Option (Grid 12) := box12112_12_gram578_leftRows.map Grid.ofRows
private theorem box12112_12_gram578_left_eq : splitChild? row12112Orientation.signs box12112_12_gram577_left 0 0 3 6 (50268882868830) false = box12112_12_gram578_left := by decide +kernel

private def box12112_12_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram577_left 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram578_right : Option (Grid 12) := box12112_12_gram578_rightRows.map Grid.ofRows
private theorem box12112_12_gram578_right_eq : splitChild? row12112Orientation.signs box12112_12_gram577_left 0 0 3 6 (50268882868830) true = box12112_12_gram578_right := by decide +kernel

private def box12112_12_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram578_left.bind (run row12112Orientation.signs 9 0x768386909071706376839362906261326032))).map Grid.toRows)
private def box12112_12_gram579_run0 : Option (Grid 12) := box12112_12_gram579_run0Rows.map Grid.ofRows
private theorem box12112_12_gram579_run0_eq : (box12112_12_gram578_left.bind (run row12112Orientation.signs 9 0x768386909071706376839362906261326032)) = box12112_12_gram579_run0 := by decide +kernel

private theorem box12112_12_gram579_run : box12112_12_gram578_left.bind (run row12112Orientation.signs 9 0x768386909071706376839362906261326032) = box12112_12_gram579_run0 :=
  box12112_12_gram579_run0_eq

private def box12112_12_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram579_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram579_left : Option (Grid 12) := box12112_12_gram579_leftRows.map Grid.ofRows
private theorem box12112_12_gram579_left_eq : splitChild? row12112Orientation.signs box12112_12_gram579_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram579_left := by decide +kernel

private def box12112_12_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram579_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram579_right : Option (Grid 12) := box12112_12_gram579_rightRows.map Grid.ofRows
private theorem box12112_12_gram579_right_eq : splitChild? row12112Orientation.signs box12112_12_gram579_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram579_right := by decide +kernel

private def box12112_12_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram579_left.bind (run row12112Orientation.signs 11 0x61946430432143914031936243919271728391838132))).map Grid.toRows)
private def box12112_12_gram580_run0 : Option (Grid 12) := box12112_12_gram580_run0Rows.map Grid.ofRows
private theorem box12112_12_gram580_run0_eq : (box12112_12_gram579_left.bind (run row12112Orientation.signs 11 0x61946430432143914031936243919271728391838132)) = box12112_12_gram580_run0 := by decide +kernel

private theorem box12112_12_gram580_run : box12112_12_gram579_left.bind (run row12112Orientation.signs 11 0x61946430432143914031936243919271728391838132) = box12112_12_gram580_run0 :=
  box12112_12_gram580_run0_eq

def box12112_12_gram580 : Tree 12 := .close 11 0x61946430432143914031936243919271728391838132
private theorem box12112_12_gram580_checked : box12112_12_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram579_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram580_run (by decide +kernel)

private def box12112_12_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram579_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5b563b2639582b372b1729271a1947183b26391825182b372653281328130b276768372837263806353828632))).map Grid.toRows)
private def box12112_12_gram581_run0 : Option (Grid 12) := box12112_12_gram581_run0Rows.map Grid.ofRows
private theorem box12112_12_gram581_run0_eq : (box12112_12_gram579_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5b563b2639582b372b1729271a1947183b26391825182b372653281328130b276768372837263806353828632)) = box12112_12_gram581_run0 := by decide +kernel

private theorem box12112_12_gram581_run : box12112_12_gram579_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5b563b2639582b372b1729271a1947183b26391825182b372653281328130b276768372837263806353828632) = box12112_12_gram581_run0 :=
  box12112_12_gram581_run0_eq

def box12112_12_gram581 : Tree 12 := .close 32 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5b563b2639582b372b1729271a1947183b26391825182b372653281328130b276768372837263806353828632
private theorem box12112_12_gram581_checked : box12112_12_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram579_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram581_run (by decide +kernel)

def box12112_12_gram579 : Tree 12 := .split 9 0x768386909071706376839362906261326032 2 8 (-101493843031803) box12112_12_gram580 box12112_12_gram581
private theorem box12112_12_gram579_checked : box12112_12_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram579_run box12112_12_gram579_left_eq box12112_12_gram579_right_eq box12112_12_gram580_checked box12112_12_gram581_checked

private def box12112_12_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram578_right.bind (run row12112Orientation.signs 6 0x7063a1947683936291626132))).map Grid.toRows)
private def box12112_12_gram582_run0 : Option (Grid 12) := box12112_12_gram582_run0Rows.map Grid.ofRows
private theorem box12112_12_gram582_run0_eq : (box12112_12_gram578_right.bind (run row12112Orientation.signs 6 0x7063a1947683936291626132)) = box12112_12_gram582_run0 := by decide +kernel

private theorem box12112_12_gram582_run : box12112_12_gram578_right.bind (run row12112Orientation.signs 6 0x7063a1947683936291626132) = box12112_12_gram582_run0 :=
  box12112_12_gram582_run0_eq

private def box12112_12_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram582_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram582_left : Option (Grid 12) := box12112_12_gram582_leftRows.map Grid.ofRows
private theorem box12112_12_gram582_left_eq : splitChild? row12112Orientation.signs box12112_12_gram582_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram582_left := by decide +kernel

private def box12112_12_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram582_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram582_right : Option (Grid 12) := box12112_12_gram582_rightRows.map Grid.ofRows
private theorem box12112_12_gram582_right_eq : splitChild? row12112Orientation.signs box12112_12_gram582_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram582_right := by decide +kernel

private def box12112_12_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram582_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132))).map Grid.toRows)
private def box12112_12_gram583_run0 : Option (Grid 12) := box12112_12_gram583_run0Rows.map Grid.ofRows
private theorem box12112_12_gram583_run0_eq : (box12112_12_gram582_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132)) = box12112_12_gram583_run0 := by decide +kernel

private theorem box12112_12_gram583_run : box12112_12_gram582_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132) = box12112_12_gram583_run0 :=
  box12112_12_gram583_run0_eq

def box12112_12_gram583 : Tree 12 := .close 10 0x6194643040314321439193629271728391838132
private theorem box12112_12_gram583_checked : box12112_12_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram582_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram583_run (by decide +kernel)

private def box12112_12_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram582_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b5635182b37281328173b263b37265327132728353827280))).map Grid.toRows)
private def box12112_12_gram584_run0 : Option (Grid 12) := box12112_12_gram584_run0Rows.map Grid.ofRows
private theorem box12112_12_gram584_run0_eq : (box12112_12_gram582_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b5635182b37281328173b263b37265327132728353827280)) = box12112_12_gram584_run0 := by decide +kernel

private theorem box12112_12_gram584_run : box12112_12_gram582_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b5635182b37281328173b263b37265327132728353827280) = box12112_12_gram584_run0 :=
  box12112_12_gram584_run0_eq

def box12112_12_gram584 : Tree 12 := .close 14 0x21b7b1a5b5635182b37281328173b263b37265327132728353827280
private theorem box12112_12_gram584_checked : box12112_12_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram584_run (by decide +kernel)

def box12112_12_gram582 : Tree 12 := .split 6 0x7063a1947683936291626132 2 8 (-101493843031803) box12112_12_gram583 box12112_12_gram584
private theorem box12112_12_gram582_checked : box12112_12_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram582_run box12112_12_gram582_left_eq box12112_12_gram582_right_eq box12112_12_gram583_checked box12112_12_gram584_checked

def box12112_12_gram578 : Tree 12 := .split 0 0x0 3 6 (50268882868830) box12112_12_gram579 box12112_12_gram582
private theorem box12112_12_gram578_checked : box12112_12_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram578_run box12112_12_gram578_left_eq box12112_12_gram578_right_eq box12112_12_gram579_checked box12112_12_gram582_checked

private def box12112_12_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram577_right.bind (run row12112Orientation.signs 32 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873b863b563b2636532b1325132b3875386a194b873b863b26391626532b38753869286b873b8636182b37286326532862176837283658253825082865281328032))).map Grid.toRows)
private def box12112_12_gram585_run0 : Option (Grid 12) := box12112_12_gram585_run0Rows.map Grid.ofRows
private theorem box12112_12_gram585_run0_eq : (box12112_12_gram577_right.bind (run row12112Orientation.signs 32 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873b863b563b2636532b1325132b3875386a194b873b863b26391626532b38753869286b873b8636182b37286326532862176837283658253825082865281328032)) = box12112_12_gram585_run0 := by decide +kernel

private def box12112_12_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram585_run0.bind (run row12112Orientation.signs 32 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873))).map Grid.toRows)
private def box12112_12_gram585_run32 : Option (Grid 12) := box12112_12_gram585_run32Rows.map Grid.ofRows
private theorem box12112_12_gram585_run32_eq : (box12112_12_gram585_run0.bind (run row12112Orientation.signs 32 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873)) = box12112_12_gram585_run32 := by decide +kernel

private def box12112_12_gram585_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram585_run32.bind (run row12112Orientation.signs 8 0x21b7b1a551a4b5a37183b5637263a352))).map Grid.toRows)
private def box12112_12_gram585_run64 : Option (Grid 12) := box12112_12_gram585_run64Rows.map Grid.ofRows
private theorem box12112_12_gram585_run64_eq : (box12112_12_gram585_run32.bind (run row12112Orientation.signs 8 0x21b7b1a551a4b5a37183b5637263a352)) = box12112_12_gram585_run64 := by decide +kernel

private theorem box12112_12_gram585_run : box12112_12_gram577_right.bind (run row12112Orientation.signs 72 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873b863b563b2636532b1325132b3875386a194b873b863b26391626532b38753869286b873b8636182b37286326532862176837283658253825082865281328032) = box12112_12_gram585_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873b863b563b2636532b1325132b3875386a194b873b863b26391626532b38753869286b873b8636182b37286326532862176837283658253825082865281328032 box12112_12_gram585_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873 box12112_12_gram585_run32_eq (box12112_12_gram585_run64_eq))

def box12112_12_gram585 : Tree 12 := .close 72 0x21b7b1a551a4b5a37183b5637263a352a1528152a2b15461a251a321a32051baa2b8a0b8b387a3b6a8b5b1a5b873b563b263b0638063a182a052b8326532b1325132a2b1a251b3875386a8b5b1a5b873b863b563b2636532b1325132b3875386a194b873b863b26391626532b38753869286b873b8636182b37286326532862176837283658253825082865281328032
private theorem box12112_12_gram585_checked : box12112_12_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram577_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram585_run (by decide +kernel)

def box12112_12_gram577 : Tree 12 := .split 7 0xb160b2639163b063936261326130 2 8 (-89861023753828) box12112_12_gram578 box12112_12_gram585
private theorem box12112_12_gram577_checked : box12112_12_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram577_run box12112_12_gram577_left_eq box12112_12_gram577_right_eq box12112_12_gram578_checked box12112_12_gram585_checked

def box12112_12_gram565 : Tree 12 := .split 2 0x92717283 3 6 (38275011048465) box12112_12_gram566 box12112_12_gram577
private theorem box12112_12_gram565_checked : box12112_12_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram565_run box12112_12_gram565_left_eq box12112_12_gram565_right_eq box12112_12_gram566_checked box12112_12_gram577_checked

private def box12112_12_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram564_right.bind (run row12112Orientation.signs 20 0x71547483718381635482618251827481438175218421428572837183826381636382618286528132))).map Grid.toRows)
private def box12112_12_gram586_run0 : Option (Grid 12) := box12112_12_gram586_run0Rows.map Grid.ofRows
private theorem box12112_12_gram586_run0_eq : (box12112_12_gram564_right.bind (run row12112Orientation.signs 20 0x71547483718381635482618251827481438175218421428572837183826381636382618286528132)) = box12112_12_gram586_run0 := by decide +kernel

private theorem box12112_12_gram586_run : box12112_12_gram564_right.bind (run row12112Orientation.signs 20 0x71547483718381635482618251827481438175218421428572837183826381636382618286528132) = box12112_12_gram586_run0 :=
  box12112_12_gram586_run0_eq

def box12112_12_gram586 : Tree 12 := .close 20 0x71547483718381635482618251827481438175218421428572837183826381636382618286528132
private theorem box12112_12_gram586_checked : box12112_12_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram564_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram586_run (by decide +kernel)

def box12112_12_gram564 : Tree 12 := .split 6 0x513251205062865265326032 2 8 (-66595385197878) box12112_12_gram565 box12112_12_gram586
private theorem box12112_12_gram564_checked : box12112_12_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram563_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram564_run box12112_12_gram564_left_eq box12112_12_gram564_right_eq box12112_12_gram565_checked box12112_12_gram586_checked

private def box12112_12_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram563_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_12_gram587_run0 : Option (Grid 12) := box12112_12_gram587_run0Rows.map Grid.ofRows
private theorem box12112_12_gram587_run0_eq : (box12112_12_gram563_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_12_gram587_run0 := by decide +kernel

private theorem box12112_12_gram587_run : box12112_12_gram563_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_12_gram587_run0 :=
  box12112_12_gram587_run0_eq

private def box12112_12_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram587_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram587_left : Option (Grid 12) := box12112_12_gram587_leftRows.map Grid.ofRows
private theorem box12112_12_gram587_left_eq : splitChild? row12112Orientation.signs box12112_12_gram587_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram587_left := by decide +kernel

private def box12112_12_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram587_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram587_right : Option (Grid 12) := box12112_12_gram587_rightRows.map Grid.ofRows
private theorem box12112_12_gram587_right_eq : splitChild? row12112Orientation.signs box12112_12_gram587_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram587_right := by decide +kernel

private def box12112_12_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram587_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_12_gram588_run0 : Option (Grid 12) := box12112_12_gram588_run0Rows.map Grid.ofRows
private theorem box12112_12_gram588_run0_eq : (box12112_12_gram587_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_12_gram588_run0 := by decide +kernel

private theorem box12112_12_gram588_run : box12112_12_gram587_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_12_gram588_run0 :=
  box12112_12_gram588_run0_eq

private def box12112_12_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram588_run0 0 0 3 6 (86250498329925) false).map Grid.toRows)
private def box12112_12_gram588_left : Option (Grid 12) := box12112_12_gram588_leftRows.map Grid.ofRows
private theorem box12112_12_gram588_left_eq : splitChild? row12112Orientation.signs box12112_12_gram588_run0 0 0 3 6 (86250498329925) false = box12112_12_gram588_left := by decide +kernel

private def box12112_12_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram588_run0 0 0 3 6 (86250498329925) true).map Grid.toRows)
private def box12112_12_gram588_right : Option (Grid 12) := box12112_12_gram588_rightRows.map Grid.ofRows
private theorem box12112_12_gram588_right_eq : splitChild? row12112Orientation.signs box12112_12_gram588_run0 0 0 3 6 (86250498329925) true = box12112_12_gram588_right := by decide +kernel

private def box12112_12_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram588_left.bind (run row12112Orientation.signs 31 0x6194643242616421432142304296409661944031432164304230403143214210439140319362439192719071726370639162768391639362906261326032))).map Grid.toRows)
private def box12112_12_gram589_run0 : Option (Grid 12) := box12112_12_gram589_run0Rows.map Grid.ofRows
private theorem box12112_12_gram589_run0_eq : (box12112_12_gram588_left.bind (run row12112Orientation.signs 31 0x6194643242616421432142304296409661944031432164304230403143214210439140319362439192719071726370639162768391639362906261326032)) = box12112_12_gram589_run0 := by decide +kernel

private theorem box12112_12_gram589_run : box12112_12_gram588_left.bind (run row12112Orientation.signs 31 0x6194643242616421432142304296409661944031432164304230403143214210439140319362439192719071726370639162768391639362906261326032) = box12112_12_gram589_run0 :=
  box12112_12_gram589_run0_eq

def box12112_12_gram589 : Tree 12 := .close 31 0x6194643242616421432142304296409661944031432164304230403143214210439140319362439192719071726370639162768391639362906261326032
private theorem box12112_12_gram589_checked : box12112_12_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram588_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram589_run (by decide +kernel)

private def box12112_12_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram588_right.bind (run row12112Orientation.signs 32 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032))).map Grid.toRows)
private def box12112_12_gram590_run0 : Option (Grid 12) := box12112_12_gram590_run0Rows.map Grid.ofRows
private theorem box12112_12_gram590_run0_eq : (box12112_12_gram588_right.bind (run row12112Orientation.signs 32 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032)) = box12112_12_gram590_run0 := by decide +kernel

private def box12112_12_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram590_run0.bind (run row12112Orientation.signs 15 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432))).map Grid.toRows)
private def box12112_12_gram590_run32 : Option (Grid 12) := box12112_12_gram590_run32Rows.map Grid.ofRows
private theorem box12112_12_gram590_run32_eq : (box12112_12_gram590_run0.bind (run row12112Orientation.signs 15 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432)) = box12112_12_gram590_run32 := by decide +kernel

private theorem box12112_12_gram590_run : box12112_12_gram588_right.bind (run row12112Orientation.signs 47 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032) = box12112_12_gram590_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032 box12112_12_gram590_run0_eq (box12112_12_gram590_run32_eq)

def box12112_12_gram590 : Tree 12 := .close 47 0xb142b432b132b26142614230b387b1a46194b873b172b342a142b4326432b2614031432142304296b1a46194b172b43264324031432142304296b263403143216430423042104031432172634391b120a1947683b0639362916261326032
private theorem box12112_12_gram590_checked : box12112_12_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram590_run (by decide +kernel)

def box12112_12_gram588 : Tree 12 := .split 2 0x92717283 3 6 (86250498329925) box12112_12_gram589 box12112_12_gram590
private theorem box12112_12_gram588_checked : box12112_12_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram587_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram588_run box12112_12_gram588_left_eq box12112_12_gram588_right_eq box12112_12_gram589_checked box12112_12_gram590_checked

private def box12112_12_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram587_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_12_gram591_run0 : Option (Grid 12) := box12112_12_gram591_run0Rows.map Grid.ofRows
private theorem box12112_12_gram591_run0_eq : (box12112_12_gram587_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_12_gram591_run0 := by decide +kernel

private theorem box12112_12_gram591_run : box12112_12_gram587_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_12_gram591_run0 :=
  box12112_12_gram591_run0_eq

def box12112_12_gram591 : Tree 12 := .close 3 0x816286328132
private theorem box12112_12_gram591_checked : box12112_12_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram591_run (by decide +kernel)

def box12112_12_gram587 : Tree 12 := .split 2 0x86736132 2 8 (-66595385197878) box12112_12_gram588 box12112_12_gram591
private theorem box12112_12_gram587_checked : box12112_12_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram563_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram587_run box12112_12_gram587_left_eq box12112_12_gram587_right_eq box12112_12_gram588_checked box12112_12_gram591_checked

def box12112_12_gram563 : Tree 12 := .split 19 0x2130421032102130321021303210213032102130321021303210213061203210425372302130 3 6 (62262754689195) box12112_12_gram564 box12112_12_gram587
theorem box12112_12_gram563_checked : box12112_12_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram563_run box12112_12_gram563_left_eq box12112_12_gram563_right_eq box12112_12_gram564_checked box12112_12_gram587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
