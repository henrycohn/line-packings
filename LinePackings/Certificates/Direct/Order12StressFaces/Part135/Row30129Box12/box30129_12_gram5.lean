module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram4_left.bind (run row30129Orientation.signs 8 0x42959154549191545491915454919154))).map Grid.toRows)
private def box30129_12_gram5_run0 : Option (Grid 12) := box30129_12_gram5_run0Rows.map Grid.ofRows
private theorem box30129_12_gram5_run0_eq : (box30129_12_gram4_left.bind (run row30129Orientation.signs 8 0x42959154549191545491915454919154)) = box30129_12_gram5_run0 := by decide +kernel

private theorem box30129_12_gram5_run : box30129_12_gram4_left.bind (run row30129Orientation.signs 8 0x42959154549191545491915454919154) = box30129_12_gram5_run0 :=
  box30129_12_gram5_run0_eq

private def box30129_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram5_run0 0 0 2 8 (-173693487255782) false).map Grid.toRows)
private def box30129_12_gram5_left : Option (Grid 12) := box30129_12_gram5_leftRows.map Grid.ofRows
private theorem box30129_12_gram5_left_eq : splitChild? row30129Orientation.signs box30129_12_gram5_run0 0 0 2 8 (-173693487255782) false = box30129_12_gram5_left := by decide +kernel

private def box30129_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram5_run0 0 0 2 8 (-173693487255782) true).map Grid.toRows)
private def box30129_12_gram5_right : Option (Grid 12) := box30129_12_gram5_rightRows.map Grid.ofRows
private theorem box30129_12_gram5_right_eq : splitChild? row30129Orientation.signs box30129_12_gram5_run0 0 0 2 8 (-173693487255782) true = box30129_12_gram5_right := by decide +kernel

private def box30129_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram5_left.bind (run row30129Orientation.signs 2 0xb4855491))).map Grid.toRows)
private def box30129_12_gram6_run0 : Option (Grid 12) := box30129_12_gram6_run0Rows.map Grid.ofRows
private theorem box30129_12_gram6_run0_eq : (box30129_12_gram5_left.bind (run row30129Orientation.signs 2 0xb4855491)) = box30129_12_gram6_run0 := by decide +kernel

private theorem box30129_12_gram6_run : box30129_12_gram5_left.bind (run row30129Orientation.signs 2 0xb4855491) = box30129_12_gram6_run0 :=
  box30129_12_gram6_run0_eq

private def box30129_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram6_run0 0 0 5 8 (-112005209142664) false).map Grid.toRows)
private def box30129_12_gram6_left : Option (Grid 12) := box30129_12_gram6_leftRows.map Grid.ofRows
private theorem box30129_12_gram6_left_eq : splitChild? row30129Orientation.signs box30129_12_gram6_run0 0 0 5 8 (-112005209142664) false = box30129_12_gram6_left := by decide +kernel

private def box30129_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram6_run0 0 0 5 8 (-112005209142664) true).map Grid.toRows)
private def box30129_12_gram6_right : Option (Grid 12) := box30129_12_gram6_rightRows.map Grid.ofRows
private theorem box30129_12_gram6_right_eq : splitChild? row30129Orientation.signs box30129_12_gram6_run0 0 0 5 8 (-112005209142664) true = box30129_12_gram6_right := by decide +kernel

private def box30129_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba21baa2b886b564b5a1b581b57195ba85b265759465828652a052805285ba74b964b8a2b886b5b7a5ba85a285b265b194b7546582865285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_12_gram7_run0 : Option (Grid 12) := box30129_12_gram7_run0Rows.map Grid.ofRows
private theorem box30129_12_gram7_run0_eq : (box30129_12_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba21baa2b886b564b5a1b581b57195ba85b265759465828652a052805285ba74b964b8a2b886b5b7a5ba85a285b265b194b7546582865285bab5a8ba85b485b185)) = box30129_12_gram7_run0 := by decide +kernel

private def box30129_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba))).map Grid.toRows)
private def box30129_12_gram7_run32 : Option (Grid 12) := box30129_12_gram7_run32Rows.map Grid.ofRows
private theorem box30129_12_gram7_run32_eq : (box30129_12_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba)) = box30129_12_gram7_run32 := by decide +kernel

private def box30129_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram7_run32.bind (run row30129Orientation.signs 8 0x6073764270a160a1a071a061a0b572a5))).map Grid.toRows)
private def box30129_12_gram7_run64 : Option (Grid 12) := box30129_12_gram7_run64Rows.map Grid.ofRows
private theorem box30129_12_gram7_run64_eq : (box30129_12_gram7_run32.bind (run row30129Orientation.signs 8 0x6073764270a160a1a071a061a0b572a5)) = box30129_12_gram7_run64 := by decide +kernel

private theorem box30129_12_gram7_run : box30129_12_gram6_left.bind (run row30129Orientation.signs 72 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba21baa2b886b564b5a1b581b57195ba85b265759465828652a052805285ba74b964b8a2b886b5b7a5ba85a285b265b194b7546582865285bab5a8ba85b485b185) = box30129_12_gram7_run64 :=
  run_from_eq row30129Orientation.signs 32 40 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba21baa2b886b564b5a1b581b57195ba85b265759465828652a052805285ba74b964b8a2b886b5b7a5ba85a285b265b194b7546582865285bab5a8ba85b485b185 box30129_12_gram7_run0_eq (run_from_eq row30129Orientation.signs 32 8 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba box30129_12_gram7_run32_eq (box30129_12_gram7_run64_eq))

def box30129_12_gram7 : Tree 12 := .close 72 0x6073764270a160a1a071a061a0b572a564857063b06286526152a052764260a1a0814251502185ba61baa6b8a2b8a6b564b5a1b521b5b2a572a5ba856485a285b26560546582865261525081408185ba21baa2b886b564b5a1b581b57195ba85b265759465828652a052805285ba74b964b8a2b886b5b7a5ba85a285b265b194b7546582865285bab5a8ba85b485b185
private theorem box30129_12_gram7_checked : box30129_12_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram7_run (by decide +kernel)

private def box30129_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram6_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_12_gram8_run0 : Option (Grid 12) := box30129_12_gram8_run0Rows.map Grid.ofRows
private theorem box30129_12_gram8_run0_eq : (box30129_12_gram6_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_12_gram8_run0 := by decide +kernel

private theorem box30129_12_gram8_run : box30129_12_gram6_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_12_gram8_run0 :=
  box30129_12_gram8_run0_eq

private def box30129_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram8_run0 0 0 2 8 (-191142018592211) false).map Grid.toRows)
private def box30129_12_gram8_left : Option (Grid 12) := box30129_12_gram8_leftRows.map Grid.ofRows
private theorem box30129_12_gram8_left_eq : splitChild? row30129Orientation.signs box30129_12_gram8_run0 0 0 2 8 (-191142018592211) false = box30129_12_gram8_left := by decide +kernel

private def box30129_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram8_run0 0 0 2 8 (-191142018592211) true).map Grid.toRows)
private def box30129_12_gram8_right : Option (Grid 12) := box30129_12_gram8_rightRows.map Grid.ofRows
private theorem box30129_12_gram8_right_eq : splitChild? row30129Orientation.signs box30129_12_gram8_run0 0 0 2 8 (-191142018592211) true = box30129_12_gram8_right := by decide +kernel

private def box30129_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram8_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_12_gram9_run0 : Option (Grid 12) := box30129_12_gram9_run0Rows.map Grid.ofRows
private theorem box30129_12_gram9_run0_eq : (box30129_12_gram8_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_12_gram9_run0 := by decide +kernel

private theorem box30129_12_gram9_run : box30129_12_gram8_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_12_gram9_run0 :=
  box30129_12_gram9_run0_eq

private def box30129_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram9_run0 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram9_left : Option (Grid 12) := box30129_12_gram9_leftRows.map Grid.ofRows
private theorem box30129_12_gram9_left_eq : splitChild? row30129Orientation.signs box30129_12_gram9_run0 0 0 5 8 (-98993844978408) false = box30129_12_gram9_left := by decide +kernel

private def box30129_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram9_run0 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram9_right : Option (Grid 12) := box30129_12_gram9_rightRows.map Grid.ofRows
private theorem box30129_12_gram9_right_eq : splitChild? row30129Orientation.signs box30129_12_gram9_run0 0 0 5 8 (-98993844978408) true = box30129_12_gram9_right := by decide +kernel

private def box30129_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram9_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652))).map Grid.toRows)
private def box30129_12_gram10_run0 : Option (Grid 12) := box30129_12_gram10_run0Rows.map Grid.ofRows
private theorem box30129_12_gram10_run0_eq : (box30129_12_gram9_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652)) = box30129_12_gram10_run0 := by decide +kernel

private theorem box30129_12_gram10_run : box30129_12_gram9_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652) = box30129_12_gram10_run0 :=
  box30129_12_gram10_run0_eq

def box30129_12_gram10 : Tree 12 := .close 6 0x865265b8b5a886b565828652
private theorem box30129_12_gram10_checked : box30129_12_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram10_run (by decide +kernel)

private def box30129_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram9_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_12_gram11_run0 : Option (Grid 12) := box30129_12_gram11_run0Rows.map Grid.ofRows
private theorem box30129_12_gram11_run0_eq : (box30129_12_gram9_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_12_gram11_run0 := by decide +kernel

private theorem box30129_12_gram11_run : box30129_12_gram9_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_12_gram11_run0 :=
  box30129_12_gram11_run0_eq

def box30129_12_gram11 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_12_gram11_checked : box30129_12_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram11_run (by decide +kernel)

def box30129_12_gram9 : Tree 12 := .split 2 0x65828652 5 8 (-98993844978408) box30129_12_gram10 box30129_12_gram11
private theorem box30129_12_gram9_checked : box30129_12_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram9_run box30129_12_gram9_left_eq box30129_12_gram9_right_eq box30129_12_gram10_checked box30129_12_gram11_checked

private def box30129_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram8_right.bind (run row30129Orientation.signs 21 0x64b886b56582865286b5658286526582a6b886b542852194a6826582865242b8b2a886b5a285b2656582))).map Grid.toRows)
private def box30129_12_gram12_run0 : Option (Grid 12) := box30129_12_gram12_run0Rows.map Grid.ofRows
private theorem box30129_12_gram12_run0_eq : (box30129_12_gram8_right.bind (run row30129Orientation.signs 21 0x64b886b56582865286b5658286526582a6b886b542852194a6826582865242b8b2a886b5a285b2656582)) = box30129_12_gram12_run0 := by decide +kernel

private theorem box30129_12_gram12_run : box30129_12_gram8_right.bind (run row30129Orientation.signs 21 0x64b886b56582865286b5658286526582a6b886b542852194a6826582865242b8b2a886b5a285b2656582) = box30129_12_gram12_run0 :=
  box30129_12_gram12_run0_eq

private def box30129_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram12_run0 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram12_left : Option (Grid 12) := box30129_12_gram12_leftRows.map Grid.ofRows
private theorem box30129_12_gram12_left_eq : splitChild? row30129Orientation.signs box30129_12_gram12_run0 0 0 5 8 (-98993844978408) false = box30129_12_gram12_left := by decide +kernel

private def box30129_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram12_run0 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram12_right : Option (Grid 12) := box30129_12_gram12_rightRows.map Grid.ofRows
private theorem box30129_12_gram12_right_eq : splitChild? row30129Orientation.signs box30129_12_gram12_run0 0 0 5 8 (-98993844978408) true = box30129_12_gram12_right := by decide +kernel

private def box30129_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram12_left.bind (run row30129Orientation.signs 32 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161baa6b864b8a2b8b28686b572a5ba85a685648575a4b194a95465828652a052408142b8b5a874a8b2a886b5b485a485a285b185a465b26581546582865280526142))).map Grid.toRows)
private def box30129_12_gram13_run0 : Option (Grid 12) := box30129_12_gram13_run0Rows.map Grid.ofRows
private theorem box30129_12_gram13_run0_eq : (box30129_12_gram12_left.bind (run row30129Orientation.signs 32 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161baa6b864b8a2b8b28686b572a5ba85a685648575a4b194a95465828652a052408142b8b5a874a8b2a886b5b485a485a285b185a465b26581546582865280526142)) = box30129_12_gram13_run0 := by decide +kernel

private def box30129_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram13_run0.bind (run row30129Orientation.signs 28 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161ba))).map Grid.toRows)
private def box30129_12_gram13_run32 : Option (Grid 12) := box30129_12_gram13_run32Rows.map Grid.ofRows
private theorem box30129_12_gram13_run32_eq : (box30129_12_gram13_run0.bind (run row30129Orientation.signs 28 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161ba)) = box30129_12_gram13_run32 := by decide +kernel

private theorem box30129_12_gram13_run : box30129_12_gram12_left.bind (run row30129Orientation.signs 60 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161baa6b864b8a2b8b28686b572a5ba85a685648575a4b194a95465828652a052408142b8b5a874a8b2a886b5b485a485a285b185a465b26581546582865280526142) = box30129_12_gram13_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161baa6b864b8a2b8b28686b572a5ba85a685648575a4b194a95465828652a052408142b8b5a874a8b2a886b5b485a485a285b185a465b26581546582865280526142 box30129_12_gram13_run0_eq (box30129_12_gram13_run32_eq)

def box30129_12_gram13 : Tree 12 := .close 60 0x7410719575a470634062764260a161baa6b864b8b4a842a886b5a685a465a165768460546073a092a68265828652615276429051504161baa6b864b8a2b8b28686b572a5ba85a685648575a4b194a95465828652a052408142b8b5a874a8b2a886b5b485a485a285b185a465b26581546582865280526142
private theorem box30129_12_gram13_checked : box30129_12_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram13_run (by decide +kernel)

private def box30129_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram12_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_12_gram14_run0 : Option (Grid 12) := box30129_12_gram14_run0Rows.map Grid.ofRows
private theorem box30129_12_gram14_run0_eq : (box30129_12_gram12_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_12_gram14_run0 := by decide +kernel

private theorem box30129_12_gram14_run : box30129_12_gram12_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_12_gram14_run0 :=
  box30129_12_gram14_run0_eq

def box30129_12_gram14 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_12_gram14_checked : box30129_12_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram14_run (by decide +kernel)

def box30129_12_gram12 : Tree 12 := .split 21 0x64b886b56582865286b5658286526582a6b886b542852194a6826582865242b8b2a886b5a285b2656582 5 8 (-98993844978408) box30129_12_gram13 box30129_12_gram14
private theorem box30129_12_gram12_checked : box30129_12_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram12_run box30129_12_gram12_left_eq box30129_12_gram12_right_eq box30129_12_gram13_checked box30129_12_gram14_checked

def box30129_12_gram8 : Tree 12 := .split 1 0x8652 2 8 (-191142018592211) box30129_12_gram9 box30129_12_gram12
private theorem box30129_12_gram8_checked : box30129_12_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram8_run box30129_12_gram8_left_eq box30129_12_gram8_right_eq box30129_12_gram9_checked box30129_12_gram12_checked

def box30129_12_gram6 : Tree 12 := .split 2 0xb4855491 5 8 (-112005209142664) box30129_12_gram7 box30129_12_gram8
private theorem box30129_12_gram6_checked : box30129_12_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram6_run box30129_12_gram6_left_eq box30129_12_gram6_right_eq box30129_12_gram7_checked box30129_12_gram8_checked

private def box30129_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram5_right.bind (run row30129Orientation.signs 19 0xb19454917195b485759491545491915454919154549191545491915454919154549191545491))).map Grid.toRows)
private def box30129_12_gram15_run0 : Option (Grid 12) := box30129_12_gram15_run0Rows.map Grid.ofRows
private theorem box30129_12_gram15_run0_eq : (box30129_12_gram5_right.bind (run row30129Orientation.signs 19 0xb19454917195b485759491545491915454919154549191545491915454919154549191545491)) = box30129_12_gram15_run0 := by decide +kernel

private theorem box30129_12_gram15_run : box30129_12_gram5_right.bind (run row30129Orientation.signs 19 0xb19454917195b485759491545491915454919154549191545491915454919154549191545491) = box30129_12_gram15_run0 :=
  box30129_12_gram15_run0_eq

private def box30129_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram15_run0 0 0 5 8 (-112005209142664) false).map Grid.toRows)
private def box30129_12_gram15_left : Option (Grid 12) := box30129_12_gram15_leftRows.map Grid.ofRows
private theorem box30129_12_gram15_left_eq : splitChild? row30129Orientation.signs box30129_12_gram15_run0 0 0 5 8 (-112005209142664) false = box30129_12_gram15_left := by decide +kernel

private def box30129_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram15_run0 0 0 5 8 (-112005209142664) true).map Grid.toRows)
private def box30129_12_gram15_right : Option (Grid 12) := box30129_12_gram15_rightRows.map Grid.ofRows
private theorem box30129_12_gram15_right_eq : splitChild? row30129Orientation.signs box30129_12_gram15_run0 0 0 5 8 (-112005209142664) true = box30129_12_gram15_right := by decide +kernel

private def box30129_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram15_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b57195ba85b2657594215461526542317085ba74b971b942b864b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_12_gram16_run0 : Option (Grid 12) := box30129_12_gram16_run0Rows.map Grid.ofRows
private theorem box30129_12_gram16_run0_eq : (box30129_12_gram15_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b57195ba85b2657594215461526542317085ba74b971b942b864b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185)) = box30129_12_gram16_run0 := by decide +kernel

private def box30129_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram16_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b5))).map Grid.toRows)
private def box30129_12_gram16_run32 : Option (Grid 12) := box30129_12_gram16_run32Rows.map Grid.ofRows
private theorem box30129_12_gram16_run32_eq : (box30129_12_gram16_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b5)) = box30129_12_gram16_run32 := by decide +kernel

private def box30129_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram16_run32.bind (run row30129Orientation.signs 17 0x20616021217071206120721061b5605460737063406260527642654250b1645142b8))).map Grid.toRows)
private def box30129_12_gram16_run64 : Option (Grid 12) := box30129_12_gram16_run64Rows.map Grid.ofRows
private theorem box30129_12_gram16_run64_eq : (box30129_12_gram16_run32.bind (run row30129Orientation.signs 17 0x20616021217071206120721061b5605460737063406260527642654250b1645142b8)) = box30129_12_gram16_run64 := by decide +kernel

private theorem box30129_12_gram16_run : box30129_12_gram15_left.bind (run row30129Orientation.signs 81 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b57195ba85b2657594215461526542317085ba74b971b942b864b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185) = box30129_12_gram16_run64 :=
  run_from_eq row30129Orientation.signs 32 49 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b57195ba85b2657594215461526542317085ba74b971b942b864b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185 box30129_12_gram16_run0_eq (run_from_eq row30129Orientation.signs 32 17 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b5 box30129_12_gram16_run32_eq (box30129_12_gram16_run64_eq))

def box30129_12_gram16 : Tree 12 := .close 81 0x20616021217071206120721061b5605460737063406260527642654250b1645142b864b521b572a5a285b26572647654b0626152654260326451b2515021321085ba42b864b521b572a5ba85b265615265426451b25185ba42b861b886b564b581b57195ba85b2657594215461526542317085ba74b971b942b864b5b7a5ba85b265b1942194b754b254658285ba64b842b8b5a8b2a886b5b2a5ba85b485a285b185
private theorem box30129_12_gram16_checked : box30129_12_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram16_run (by decide +kernel)

private def box30129_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram15_right.bind (run row30129Orientation.signs 9 0x219464b842b8b2a8ba85a285b26565828652))).map Grid.toRows)
private def box30129_12_gram17_run0 : Option (Grid 12) := box30129_12_gram17_run0Rows.map Grid.ofRows
private theorem box30129_12_gram17_run0_eq : (box30129_12_gram15_right.bind (run row30129Orientation.signs 9 0x219464b842b8b2a8ba85a285b26565828652)) = box30129_12_gram17_run0 := by decide +kernel

private theorem box30129_12_gram17_run : box30129_12_gram15_right.bind (run row30129Orientation.signs 9 0x219464b842b8b2a8ba85a285b26565828652) = box30129_12_gram17_run0 :=
  box30129_12_gram17_run0_eq

private def box30129_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram17_run0 0 0 2 8 (-156244955919353) false).map Grid.toRows)
private def box30129_12_gram17_left : Option (Grid 12) := box30129_12_gram17_leftRows.map Grid.ofRows
private theorem box30129_12_gram17_left_eq : splitChild? row30129Orientation.signs box30129_12_gram17_run0 0 0 2 8 (-156244955919353) false = box30129_12_gram17_left := by decide +kernel

private def box30129_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram17_run0 0 0 2 8 (-156244955919353) true).map Grid.toRows)
private def box30129_12_gram17_right : Option (Grid 12) := box30129_12_gram17_rightRows.map Grid.ofRows
private theorem box30129_12_gram17_right_eq : splitChild? row30129Orientation.signs box30129_12_gram17_run0 0 0 2 8 (-156244955919353) true = box30129_12_gram17_right := by decide +kernel

private def box30129_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram17_left.bind (run row30129Orientation.signs 32 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161baa6b886b564b56582865281526152805240814051502186b52154a68265828652815286b521949254725465828652b2a886b572a56485a2854285658286528052))).map Grid.toRows)
private def box30129_12_gram18_run0 : Option (Grid 12) := box30129_12_gram18_run0Rows.map Grid.ofRows
private theorem box30129_12_gram18_run0_eq : (box30129_12_gram17_left.bind (run row30129Orientation.signs 32 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161baa6b886b564b56582865281526152805240814051502186b52154a68265828652815286b521949254725465828652b2a886b572a56485a2854285658286528052)) = box30129_12_gram18_run0 := by decide +kernel

private def box30129_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram18_run0.bind (run row30129Orientation.signs 32 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161ba))).map Grid.toRows)
private def box30129_12_gram18_run32 : Option (Grid 12) := box30129_12_gram18_run32Rows.map Grid.ofRows
private theorem box30129_12_gram18_run32_eq : (box30129_12_gram18_run0.bind (run row30129Orientation.signs 32 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161ba)) = box30129_12_gram18_run32 := by decide +kernel

private def box30129_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram18_run32.bind (run row30129Orientation.signs 32 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451))).map Grid.toRows)
private def box30129_12_gram18_run64 : Option (Grid 12) := box30129_12_gram18_run64Rows.map Grid.ofRows
private theorem box30129_12_gram18_run64_eq : (box30129_12_gram18_run32.bind (run row30129Orientation.signs 32 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451)) = box30129_12_gram18_run64 := by decide +kernel

private def box30129_12_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram18_run64.bind (run row30129Orientation.signs 26 0x42b872a57195b465b26570636582754264516120721086b564b57195b46576547254605470636582406286527542407164515041))).map Grid.toRows)
private def box30129_12_gram18_run96 : Option (Grid 12) := box30129_12_gram18_run96Rows.map Grid.ofRows
private theorem box30129_12_gram18_run96_eq : (box30129_12_gram18_run64.bind (run row30129Orientation.signs 26 0x42b872a57195b465b26570636582754264516120721086b564b57195b46576547254605470636582406286527542407164515041)) = box30129_12_gram18_run96 := by decide +kernel

private theorem box30129_12_gram18_run : box30129_12_gram17_left.bind (run row30129Orientation.signs 122 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161baa6b886b564b56582865281526152805240814051502186b52154a68265828652815286b521949254725465828652b2a886b572a56485a2854285658286528052) = box30129_12_gram18_run96 :=
  run_from_eq row30129Orientation.signs 32 90 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161baa6b886b564b56582865281526152805240814051502186b52154a68265828652815286b521949254725465828652b2a886b572a56485a2854285658286528052 box30129_12_gram18_run0_eq (run_from_eq row30129Orientation.signs 32 58 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161ba box30129_12_gram18_run32_eq (run_from_eq row30129Orientation.signs 32 26 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451 box30129_12_gram18_run64_eq (box30129_12_gram18_run96_eq)))

private def box30129_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram18_run96 0 0 5 8 (-98993844978408) false).map Grid.toRows)
private def box30129_12_gram18_left : Option (Grid 12) := box30129_12_gram18_leftRows.map Grid.ofRows
private theorem box30129_12_gram18_left_eq : splitChild? row30129Orientation.signs box30129_12_gram18_run96 0 0 5 8 (-98993844978408) false = box30129_12_gram18_left := by decide +kernel

private def box30129_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram18_run96 0 0 5 8 (-98993844978408) true).map Grid.toRows)
private def box30129_12_gram18_right : Option (Grid 12) := box30129_12_gram18_rightRows.map Grid.ofRows
private theorem box30129_12_gram18_right_eq : splitChild? row30129Orientation.signs box30129_12_gram18_run96 0 0 5 8 (-98993844978408) true = box30129_12_gram18_right := by decide +kernel

private def box30129_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram18_left.bind (run row30129Orientation.signs 4 0x7241217071207210))).map Grid.toRows)
private def box30129_12_gram19_run0 : Option (Grid 12) := box30129_12_gram19_run0Rows.map Grid.ofRows
private theorem box30129_12_gram19_run0_eq : (box30129_12_gram18_left.bind (run row30129Orientation.signs 4 0x7241217071207210)) = box30129_12_gram19_run0 := by decide +kernel

private theorem box30129_12_gram19_run : box30129_12_gram18_left.bind (run row30129Orientation.signs 4 0x7241217071207210) = box30129_12_gram19_run0 :=
  box30129_12_gram19_run0_eq

def box30129_12_gram19 : Tree 12 := .close 4 0x7241217071207210
private theorem box30129_12_gram19_checked : box30129_12_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram19_run (by decide +kernel)

private def box30129_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram18_right.bind (run row30129Orientation.signs 4 0x7241217071207210))).map Grid.toRows)
private def box30129_12_gram20_run0 : Option (Grid 12) := box30129_12_gram20_run0Rows.map Grid.ofRows
private theorem box30129_12_gram20_run0_eq : (box30129_12_gram18_right.bind (run row30129Orientation.signs 4 0x7241217071207210)) = box30129_12_gram20_run0 := by decide +kernel

private theorem box30129_12_gram20_run : box30129_12_gram18_right.bind (run row30129Orientation.signs 4 0x7241217071207210) = box30129_12_gram20_run0 :=
  box30129_12_gram20_run0_eq

def box30129_12_gram20 : Tree 12 := .close 4 0x7241217071207210
private theorem box30129_12_gram20_checked : box30129_12_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram20_run (by decide +kernel)

def box30129_12_gram18 : Tree 12 := .split 122 0x42b872a57195b465b26570636582754264516120721086b564b57195b4657654725460547063658240628652754240716451504171206120721086b564b560547063658240624081504186b564b5b4657654605465824062805240816451504186b564b5b4656054658240628652615280526451504186b564b5b46560546582406286526152645186b564b5b465605465824062865261526451504186b564b5b4656154605465828652615240816451504161baa6b886b564b56582865281526152805240814051502186b52154a68265828652815286b521949254725465828652b2a886b572a56485a2854285658286528052 5 8 (-98993844978408) box30129_12_gram19 box30129_12_gram20
private theorem box30129_12_gram18_checked : box30129_12_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram18_run box30129_12_gram18_left_eq box30129_12_gram18_right_eq box30129_12_gram19_checked box30129_12_gram20_checked

private def box30129_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram17_right.bind (run row30129Orientation.signs 32 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054658281528052504240814051502142b886b564b5b265b294765472542154658281528052502186b564b5648542852154658242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_12_gram21_run0 : Option (Grid 12) := box30129_12_gram21_run0Rows.map Grid.ofRows
private theorem box30129_12_gram21_run0_eq : (box30129_12_gram17_right.bind (run row30129Orientation.signs 32 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054658281528052504240814051502142b886b564b5b265b294765472542154658281528052502186b564b5648542852154658242b8b2a886b572a5a285b2656582)) = box30129_12_gram21_run0 := by decide +kernel

private def box30129_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram21_run0.bind (run row30129Orientation.signs 32 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054))).map Grid.toRows)
private def box30129_12_gram21_run32 : Option (Grid 12) := box30129_12_gram21_run32Rows.map Grid.ofRows
private theorem box30129_12_gram21_run32_eq : (box30129_12_gram21_run0.bind (run row30129Orientation.signs 32 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054)) = box30129_12_gram21_run32 := by decide +kernel

private def box30129_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram21_run32.bind (run row30129Orientation.signs 32 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265))).map Grid.toRows)
private def box30129_12_gram21_run64 : Option (Grid 12) := box30129_12_gram21_run64Rows.map Grid.ofRows
private theorem box30129_12_gram21_run64_eq : (box30129_12_gram21_run32.bind (run row30129Orientation.signs 32 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265)) = box30129_12_gram21_run64 := by decide +kernel

private def box30129_12_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram21_run64.bind (run row30129Orientation.signs 30 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b86054706340628152))).map Grid.toRows)
private def box30129_12_gram21_run96 : Option (Grid 12) := box30129_12_gram21_run96Rows.map Grid.ofRows
private theorem box30129_12_gram21_run96_eq : (box30129_12_gram21_run64.bind (run row30129Orientation.signs 30 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b86054706340628152)) = box30129_12_gram21_run96 := by decide +kernel

private theorem box30129_12_gram21_run : box30129_12_gram17_right.bind (run row30129Orientation.signs 126 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054658281528052504240814051502142b886b564b5b265b294765472542154658281528052502186b564b5648542852154658242b8b2a886b572a5a285b2656582) = box30129_12_gram21_run96 :=
  run_from_eq row30129Orientation.signs 32 94 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054658281528052504240814051502142b886b564b5b265b294765472542154658281528052502186b564b5648542852154658242b8b2a886b572a5a285b2656582 box30129_12_gram21_run0_eq (run_from_eq row30129Orientation.signs 32 62 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054 box30129_12_gram21_run32_eq (run_from_eq row30129Orientation.signs 32 30 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265 box30129_12_gram21_run64_eq (box30129_12_gram21_run96_eq)))

def box30129_12_gram21 : Tree 12 := .close 126 0x506460546073406276424071645170415041645071206120721060546073706365824062764250424081704150416450721061b8605470634062815261528052764250424081704150416450721042b886b564b5b2657254215460547063658240628152805276425042408150216450721042b886b564b56485b265b29421546054706365824062815280525042502142b886b564b56485b265b2942154605465824062504240814051502142b886b564b56485b265b29421546054658281528052504240814051502142b886b564b5b265b294765472542154658281528052502186b564b5648542852154658242b8b2a886b572a5a285b2656582
private theorem box30129_12_gram21_checked : box30129_12_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram21_run (by decide +kernel)

def box30129_12_gram17 : Tree 12 := .split 9 0x219464b842b8b2a8ba85a285b26565828652 2 8 (-156244955919353) box30129_12_gram18 box30129_12_gram21
private theorem box30129_12_gram17_checked : box30129_12_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram17_run box30129_12_gram17_left_eq box30129_12_gram17_right_eq box30129_12_gram18_checked box30129_12_gram21_checked

def box30129_12_gram15 : Tree 12 := .split 19 0xb19454917195b485759491545491915454919154549191545491915454919154549191545491 5 8 (-112005209142664) box30129_12_gram16 box30129_12_gram17
private theorem box30129_12_gram15_checked : box30129_12_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram15_run box30129_12_gram15_left_eq box30129_12_gram15_right_eq box30129_12_gram16_checked box30129_12_gram17_checked

def box30129_12_gram5 : Tree 12 := .split 8 0x42959154549191545491915454919154 2 8 (-173693487255782) box30129_12_gram6 box30129_12_gram15
theorem box30129_12_gram5_checked : box30129_12_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram5_run box30129_12_gram5_left_eq box30129_12_gram5_right_eq box30129_12_gram6_checked box30129_12_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
