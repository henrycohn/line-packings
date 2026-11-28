module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram182_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram183_run0 : Option (Grid 11) := box36653_9_gram183_run0Rows.map Grid.ofRows
private theorem box36653_9_gram183_run0_eq : (box36653_9_gram182_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram183_run0 := by decide +kernel

private theorem box36653_9_gram183_run : box36653_9_gram182_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_9_gram183_run0 :=
  box36653_9_gram183_run0_eq

private def box36653_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram183_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram183_left : Option (Grid 11) := box36653_9_gram183_leftRows.map Grid.ofRows
private theorem box36653_9_gram183_left_eq : splitChild? row36653Orientation.signs box36653_9_gram183_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram183_left := by decide +kernel

private def box36653_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram183_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram183_right : Option (Grid 11) := box36653_9_gram183_rightRows.map Grid.ofRows
private theorem box36653_9_gram183_right_eq : splitChild? row36653Orientation.signs box36653_9_gram183_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram183_right := by decide +kernel

private def box36653_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram183_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_9_gram184_run0 : Option (Grid 11) := box36653_9_gram184_run0Rows.map Grid.ofRows
private theorem box36653_9_gram184_run0_eq : (box36653_9_gram183_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5)) = box36653_9_gram184_run0 := by decide +kernel

private theorem box36653_9_gram184_run : box36653_9_gram183_left.bind (run row36653Orientation.signs 8 0x60526520a2856052405165a854a882a5) = box36653_9_gram184_run0 :=
  box36653_9_gram184_run0_eq

private def box36653_9_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram184_run0 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram184_left : Option (Grid 11) := box36653_9_gram184_leftRows.map Grid.ofRows
private theorem box36653_9_gram184_left_eq : splitChild? row36653Orientation.signs box36653_9_gram184_run0 0 0 0 5 (173368048372834) false = box36653_9_gram184_left := by decide +kernel

private def box36653_9_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram184_run0 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram184_right : Option (Grid 11) := box36653_9_gram184_rightRows.map Grid.ofRows
private theorem box36653_9_gram184_right_eq : splitChild? row36653Orientation.signs box36653_9_gram184_run0 0 0 0 5 (173368048372834) true = box36653_9_gram184_right := by decide +kernel

private def box36653_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram184_left.bind (run row36653Orientation.signs 8 0x50626041648061806450654081405410408661848063605264a0815065206120a685a0838063a052605221506520))).map Grid.toRows)
private def box36653_9_gram185_run0 : Option (Grid 11) := box36653_9_gram185_run0Rows.map Grid.ofRows
private theorem box36653_9_gram185_run0_eq : (box36653_9_gram184_left.bind (run row36653Orientation.signs 8 0x50626041648061806450654081405410408661848063605264a0815065206120a685a0838063a052605221506520)) = box36653_9_gram185_run0 := by decide +kernel

private def box36653_9_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram185_run0.bind (run row36653Orientation.signs 8 0x50626041648061806450654081405410408661848063605264a081506520))).map Grid.toRows)
private def box36653_9_gram185_run8 : Option (Grid 11) := box36653_9_gram185_run8Rows.map Grid.ofRows
private theorem box36653_9_gram185_run8_eq : (box36653_9_gram185_run0.bind (run row36653Orientation.signs 8 0x50626041648061806450654081405410408661848063605264a081506520)) = box36653_9_gram185_run8 := by decide +kernel

private def box36653_9_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram185_run8.bind (run row36653Orientation.signs 7 0x5062604164806180645065408140))).map Grid.toRows)
private def box36653_9_gram185_run16 : Option (Grid 11) := box36653_9_gram185_run16Rows.map Grid.ofRows
private theorem box36653_9_gram185_run16_eq : (box36653_9_gram185_run8.bind (run row36653Orientation.signs 7 0x5062604164806180645065408140)) = box36653_9_gram185_run16 := by decide +kernel

private theorem box36653_9_gram185_run : box36653_9_gram184_left.bind (run row36653Orientation.signs 23 0x50626041648061806450654081405410408661848063605264a0815065206120a685a0838063a052605221506520) = box36653_9_gram185_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x50626041648061806450654081405410408661848063605264a0815065206120a685a0838063a052605221506520 box36653_9_gram185_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x50626041648061806450654081405410408661848063605264a081506520 box36653_9_gram185_run8_eq (box36653_9_gram185_run16_eq))

def box36653_9_gram185 : Tree 11 := .close 23 0x50626041648061806450654081405410408661848063605264a0815065206120a685a0838063a052605221506520
private theorem box36653_9_gram185_checked : box36653_9_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram184_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram185_run (by decide +kernel)

private def box36653_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram184_right.bind (run row36653Orientation.signs 8 0x8064648064505410408680636052652064a8a68560526520))).map Grid.toRows)
private def box36653_9_gram186_run0 : Option (Grid 11) := box36653_9_gram186_run0Rows.map Grid.ofRows
private theorem box36653_9_gram186_run0_eq : (box36653_9_gram184_right.bind (run row36653Orientation.signs 8 0x8064648064505410408680636052652064a8a68560526520)) = box36653_9_gram186_run0 := by decide +kernel

private def box36653_9_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram186_run0.bind (run row36653Orientation.signs 4 0x8064648064505410))).map Grid.toRows)
private def box36653_9_gram186_run8 : Option (Grid 11) := box36653_9_gram186_run8Rows.map Grid.ofRows
private theorem box36653_9_gram186_run8_eq : (box36653_9_gram186_run0.bind (run row36653Orientation.signs 4 0x8064648064505410)) = box36653_9_gram186_run8 := by decide +kernel

private theorem box36653_9_gram186_run : box36653_9_gram184_right.bind (run row36653Orientation.signs 12 0x8064648064505410408680636052652064a8a68560526520) = box36653_9_gram186_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8064648064505410408680636052652064a8a68560526520 box36653_9_gram186_run0_eq (box36653_9_gram186_run8_eq)

def box36653_9_gram186 : Tree 11 := .close 12 0x8064648064505410408680636052652064a8a68560526520
private theorem box36653_9_gram186_checked : box36653_9_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram184_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram186_run (by decide +kernel)

def box36653_9_gram184 : Tree 11 := .split 8 0x60526520a2856052405165a854a882a5 0 5 (173368048372834) box36653_9_gram185 box36653_9_gram186
private theorem box36653_9_gram184_checked : box36653_9_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram183_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram184_run box36653_9_gram184_left_eq box36653_9_gram184_right_eq box36653_9_gram185_checked box36653_9_gram186_checked

private theorem box36653_9_gram187_run : box36653_9_gram183_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram183_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram183_right

private def box36653_9_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram183_right 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram187_left : Option (Grid 11) := box36653_9_gram187_leftRows.map Grid.ofRows
private theorem box36653_9_gram187_left_eq : splitChild? row36653Orientation.signs box36653_9_gram183_right 0 0 0 5 (173368048372834) false = box36653_9_gram187_left := by decide +kernel

private def box36653_9_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram183_right 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram187_right : Option (Grid 11) := box36653_9_gram187_rightRows.map Grid.ofRows
private theorem box36653_9_gram187_right_eq : splitChild? row36653Orientation.signs box36653_9_gram183_right 0 0 0 5 (173368048372834) true = box36653_9_gram187_right := by decide +kernel

private def box36653_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram187_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram188_run0 : Option (Grid 11) := box36653_9_gram188_run0Rows.map Grid.ofRows
private theorem box36653_9_gram188_run0_eq : (box36653_9_gram187_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram188_run0 := by decide +kernel

private theorem box36653_9_gram188_run : box36653_9_gram187_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram188_run0 :=
  box36653_9_gram188_run0_eq

private def box36653_9_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram188_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram188_left : Option (Grid 11) := box36653_9_gram188_leftRows.map Grid.ofRows
private theorem box36653_9_gram188_left_eq : splitChild? row36653Orientation.signs box36653_9_gram188_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram188_left := by decide +kernel

private def box36653_9_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram188_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram188_right : Option (Grid 11) := box36653_9_gram188_rightRows.map Grid.ofRows
private theorem box36653_9_gram188_right_eq : splitChild? row36653Orientation.signs box36653_9_gram188_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram188_right := by decide +kernel

private def box36653_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram188_left.bind (run row36653Orientation.signs 8 0x60526120a6856582a05240518250821065a8a2858150))).map Grid.toRows)
private def box36653_9_gram189_run0 : Option (Grid 11) := box36653_9_gram189_run0Rows.map Grid.ofRows
private theorem box36653_9_gram189_run0_eq : (box36653_9_gram188_left.bind (run row36653Orientation.signs 8 0x60526120a6856582a05240518250821065a8a2858150)) = box36653_9_gram189_run0 := by decide +kernel

private def box36653_9_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram189_run0.bind (run row36653Orientation.signs 3 0x60526120a685))).map Grid.toRows)
private def box36653_9_gram189_run8 : Option (Grid 11) := box36653_9_gram189_run8Rows.map Grid.ofRows
private theorem box36653_9_gram189_run8_eq : (box36653_9_gram189_run0.bind (run row36653Orientation.signs 3 0x60526120a685)) = box36653_9_gram189_run8 := by decide +kernel

private theorem box36653_9_gram189_run : box36653_9_gram188_left.bind (run row36653Orientation.signs 11 0x60526120a6856582a05240518250821065a8a2858150) = box36653_9_gram189_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60526120a6856582a05240518250821065a8a2858150 box36653_9_gram189_run0_eq (box36653_9_gram189_run8_eq)

private def box36653_9_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram189_run8 0 0 0 8 (22478031068008) false).map Grid.toRows)
private def box36653_9_gram189_left : Option (Grid 11) := box36653_9_gram189_leftRows.map Grid.ofRows
private theorem box36653_9_gram189_left_eq : splitChild? row36653Orientation.signs box36653_9_gram189_run8 0 0 0 8 (22478031068008) false = box36653_9_gram189_left := by decide +kernel

private def box36653_9_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram189_run8 0 0 0 8 (22478031068008) true).map Grid.toRows)
private def box36653_9_gram189_right : Option (Grid 11) := box36653_9_gram189_rightRows.map Grid.ofRows
private theorem box36653_9_gram189_right_eq : splitChild? row36653Orientation.signs box36653_9_gram189_run8 0 0 0 8 (22478031068008) true = box36653_9_gram189_right := by decide +kernel

private def box36653_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram189_left.bind (run row36653Orientation.signs 8 0x605260516520612065106184608364a0a6808150))).map Grid.toRows)
private def box36653_9_gram190_run0 : Option (Grid 11) := box36653_9_gram190_run0Rows.map Grid.ofRows
private theorem box36653_9_gram190_run0_eq : (box36653_9_gram189_left.bind (run row36653Orientation.signs 8 0x605260516520612065106184608364a0a6808150)) = box36653_9_gram190_run0 := by decide +kernel

private def box36653_9_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram190_run0.bind (run row36653Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36653_9_gram190_run8 : Option (Grid 11) := box36653_9_gram190_run8Rows.map Grid.ofRows
private theorem box36653_9_gram190_run8_eq : (box36653_9_gram190_run0.bind (run row36653Orientation.signs 2 0x60526051)) = box36653_9_gram190_run8 := by decide +kernel

private theorem box36653_9_gram190_run : box36653_9_gram189_left.bind (run row36653Orientation.signs 10 0x605260516520612065106184608364a0a6808150) = box36653_9_gram190_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605260516520612065106184608364a0a6808150 box36653_9_gram190_run0_eq (box36653_9_gram190_run8_eq)

def box36653_9_gram190 : Tree 11 := .close 10 0x605260516520612065106184608364a0a6808150
private theorem box36653_9_gram190_checked : box36653_9_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram189_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram190_run (by decide +kernel)

private def box36653_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram189_right.bind (run row36653Orientation.signs 8 0x612021866184608464a2405161808140541042104286408664a0a083a05260526130a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_9_gram191_run0 : Option (Grid 11) := box36653_9_gram191_run0Rows.map Grid.ofRows
private theorem box36653_9_gram191_run0_eq : (box36653_9_gram189_right.bind (run row36653Orientation.signs 8 0x612021866184608464a2405161808140541042104286408664a0a083a05260526130a386a685a2856582318082508150)) = box36653_9_gram191_run0 := by decide +kernel

private def box36653_9_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram191_run0.bind (run row36653Orientation.signs 8 0x612021866184608464a2405161808140541042104286408664a0a083a0526052))).map Grid.toRows)
private def box36653_9_gram191_run8 : Option (Grid 11) := box36653_9_gram191_run8Rows.map Grid.ofRows
private theorem box36653_9_gram191_run8_eq : (box36653_9_gram191_run0.bind (run row36653Orientation.signs 8 0x612021866184608464a2405161808140541042104286408664a0a083a0526052)) = box36653_9_gram191_run8 := by decide +kernel

private def box36653_9_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram191_run8.bind (run row36653Orientation.signs 8 0x612021866184608464a2405161808140))).map Grid.toRows)
private def box36653_9_gram191_run16 : Option (Grid 11) := box36653_9_gram191_run16Rows.map Grid.ofRows
private theorem box36653_9_gram191_run16_eq : (box36653_9_gram191_run8.bind (run row36653Orientation.signs 8 0x612021866184608464a2405161808140)) = box36653_9_gram191_run16 := by decide +kernel

private theorem box36653_9_gram191_run : box36653_9_gram189_right.bind (run row36653Orientation.signs 24 0x612021866184608464a2405161808140541042104286408664a0a083a05260526130a386a685a2856582318082508150) = box36653_9_gram191_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x612021866184608464a2405161808140541042104286408664a0a083a05260526130a386a685a2856582318082508150 box36653_9_gram191_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x612021866184608464a2405161808140541042104286408664a0a083a0526052 box36653_9_gram191_run8_eq (box36653_9_gram191_run16_eq))

def box36653_9_gram191 : Tree 11 := .close 24 0x612021866184608464a2405161808140541042104286408664a0a083a05260526130a386a685a2856582318082508150
private theorem box36653_9_gram191_checked : box36653_9_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram189_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram191_run (by decide +kernel)

def box36653_9_gram189 : Tree 11 := .split 11 0x60526120a6856582a05240518250821065a8a2858150 0 8 (22478031068008) box36653_9_gram190 box36653_9_gram191
private theorem box36653_9_gram189_checked : box36653_9_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram188_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram189_run box36653_9_gram189_left_eq box36653_9_gram189_right_eq box36653_9_gram190_checked box36653_9_gram191_checked

private def box36653_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram188_right.bind (run row36653Orientation.signs 8 0xa085a0526052531064a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_9_gram192_run0 : Option (Grid 11) := box36653_9_gram192_run0Rows.map Grid.ofRows
private theorem box36653_9_gram192_run0_eq : (box36653_9_gram188_right.bind (run row36653Orientation.signs 8 0xa085a0526052531064a8a386a685a2856582318082508150)) = box36653_9_gram192_run0 := by decide +kernel

private def box36653_9_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram192_run0.bind (run row36653Orientation.signs 4 0xa085a05260525310))).map Grid.toRows)
private def box36653_9_gram192_run8 : Option (Grid 11) := box36653_9_gram192_run8Rows.map Grid.ofRows
private theorem box36653_9_gram192_run8_eq : (box36653_9_gram192_run0.bind (run row36653Orientation.signs 4 0xa085a05260525310)) = box36653_9_gram192_run8 := by decide +kernel

private theorem box36653_9_gram192_run : box36653_9_gram188_right.bind (run row36653Orientation.signs 12 0xa085a0526052531064a8a386a685a2856582318082508150) = box36653_9_gram192_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa085a0526052531064a8a386a685a2856582318082508150 box36653_9_gram192_run0_eq (box36653_9_gram192_run8_eq)

private def box36653_9_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram192_run8 0 0 0 8 (22478031068008) false).map Grid.toRows)
private def box36653_9_gram192_left : Option (Grid 11) := box36653_9_gram192_leftRows.map Grid.ofRows
private theorem box36653_9_gram192_left_eq : splitChild? row36653Orientation.signs box36653_9_gram192_run8 0 0 0 8 (22478031068008) false = box36653_9_gram192_left := by decide +kernel

private def box36653_9_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram192_run8 0 0 0 8 (22478031068008) true).map Grid.toRows)
private def box36653_9_gram192_right : Option (Grid 11) := box36653_9_gram192_rightRows.map Grid.ofRows
private theorem box36653_9_gram192_right_eq : splitChild? row36653Orientation.signs box36653_9_gram192_run8 0 0 0 8 (22478031068008) true = box36653_9_gram192_right := by decide +kernel

private def box36653_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram192_left.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085a365618460836582a680318082508150))).map Grid.toRows)
private def box36653_9_gram193_run0 : Option (Grid 11) := box36653_9_gram193_run0Rows.map Grid.ofRows
private theorem box36653_9_gram193_run0_eq : (box36653_9_gram192_left.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085a365618460836582a680318082508150)) = box36653_9_gram193_run0 := by decide +kernel

private def box36653_9_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram193_run0.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085))).map Grid.toRows)
private def box36653_9_gram193_run8 : Option (Grid 11) := box36653_9_gram193_run8Rows.map Grid.ofRows
private theorem box36653_9_gram193_run8_eq : (box36653_9_gram193_run0.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085)) = box36653_9_gram193_run8 := by decide +kernel

private def box36653_9_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram193_run8.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680))).map Grid.toRows)
private def box36653_9_gram193_run16 : Option (Grid 11) := box36653_9_gram193_run16Rows.map Grid.ofRows
private theorem box36653_9_gram193_run16_eq : (box36653_9_gram193_run8.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680)) = box36653_9_gram193_run16 := by decide +kernel

private def box36653_9_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram193_run16.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a165))).map Grid.toRows)
private def box36653_9_gram193_run24 : Option (Grid 11) := box36653_9_gram193_run24Rows.map Grid.ofRows
private theorem box36653_9_gram193_run24_eq : (box36653_9_gram193_run16.bind (run row36653Orientation.signs 8 0xa421421042a621a642864086a685a165)) = box36653_9_gram193_run24 := by decide +kernel

private theorem box36653_9_gram193_run : box36653_9_gram192_left.bind (run row36653Orientation.signs 32 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085a365618460836582a680318082508150) = box36653_9_gram193_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085a365618460836582a680318082508150 box36653_9_gram193_run0_eq (run_from_eq row36653Orientation.signs 8 16 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085 box36653_9_gram193_run8_eq (run_from_eq row36653Orientation.signs 8 8 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680 box36653_9_gram193_run16_eq (box36653_9_gram193_run24_eq)))

def box36653_9_gram193 : Tree 11 := .close 32 0xa421421042a621a642864086a685a1656184a164645360526532613254a1a680a180325061205310321053a8a285a085a365618460836582a680318082508150
private theorem box36653_9_gram193_checked : box36653_9_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram192_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram193_run (by decide +kernel)

private def box36653_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram192_right.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8a085a365a0836582a680318082508150))).map Grid.toRows)
private def box36653_9_gram194_run0 : Option (Grid 11) := box36653_9_gram194_run0Rows.map Grid.ofRows
private theorem box36653_9_gram194_run0_eq : (box36653_9_gram192_right.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8a085a365a0836582a680318082508150)) = box36653_9_gram194_run0 := by decide +kernel

private def box36653_9_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram194_run0.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8))).map Grid.toRows)
private def box36653_9_gram194_run8 : Option (Grid 11) := box36653_9_gram194_run8Rows.map Grid.ofRows
private theorem box36653_9_gram194_run8_eq : (box36653_9_gram194_run0.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8)) = box36653_9_gram194_run8 := by decide +kernel

private def box36653_9_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram194_run8.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0836532325053a8a385a3656532a680))).map Grid.toRows)
private def box36653_9_gram194_run16 : Option (Grid 11) := box36653_9_gram194_run16Rows.map Grid.ofRows
private theorem box36653_9_gram194_run16_eq : (box36653_9_gram194_run8.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0836532325053a8a385a3656532a680)) = box36653_9_gram194_run16 := by decide +kernel

private def box36653_9_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram194_run16.bind (run row36653Orientation.signs 4 0x504154a640a6a685))).map Grid.toRows)
private def box36653_9_gram194_run24 : Option (Grid 11) := box36653_9_gram194_run24Rows.map Grid.ofRows
private theorem box36653_9_gram194_run24_eq : (box36653_9_gram194_run16.bind (run row36653Orientation.signs 4 0x504154a640a6a685)) = box36653_9_gram194_run24 := by decide +kernel

private theorem box36653_9_gram194_run : box36653_9_gram192_right.bind (run row36653Orientation.signs 28 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8a085a365a0836582a680318082508150) = box36653_9_gram194_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8a085a365a0836582a680318082508150 box36653_9_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8 box36653_9_gram194_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x504154a640a6a685a0836532325053a8a385a3656532a680 box36653_9_gram194_run16_eq (box36653_9_gram194_run24_eq)))

def box36653_9_gram194 : Tree 11 := .close 28 0x504154a640a6a685a0836532325053a8a385a3656532a68053a8a36560526532a6805310321053a8a085a365a0836582a680318082508150
private theorem box36653_9_gram194_checked : box36653_9_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram192_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram194_run (by decide +kernel)

def box36653_9_gram192 : Tree 11 := .split 12 0xa085a0526052531064a8a386a685a2856582318082508150 0 8 (22478031068008) box36653_9_gram193 box36653_9_gram194
private theorem box36653_9_gram192_checked : box36653_9_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram188_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram192_run box36653_9_gram192_left_eq box36653_9_gram192_right_eq box36653_9_gram193_checked box36653_9_gram194_checked

def box36653_9_gram188 : Tree 11 := .split 1 0x2150 5 8 (-123071375937893) box36653_9_gram189 box36653_9_gram192
private theorem box36653_9_gram188_checked : box36653_9_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram187_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram188_run box36653_9_gram188_left_eq box36653_9_gram188_right_eq box36653_9_gram189_checked box36653_9_gram192_checked

private def box36653_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram187_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram195_run0 : Option (Grid 11) := box36653_9_gram195_run0Rows.map Grid.ofRows
private theorem box36653_9_gram195_run0_eq : (box36653_9_gram187_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram195_run0 := by decide +kernel

private theorem box36653_9_gram195_run : box36653_9_gram187_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram195_run0 :=
  box36653_9_gram195_run0_eq

private def box36653_9_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram195_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram195_left : Option (Grid 11) := box36653_9_gram195_leftRows.map Grid.ofRows
private theorem box36653_9_gram195_left_eq : splitChild? row36653Orientation.signs box36653_9_gram195_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram195_left := by decide +kernel

private def box36653_9_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram195_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram195_right : Option (Grid 11) := box36653_9_gram195_rightRows.map Grid.ofRows
private theorem box36653_9_gram195_right_eq : splitChild? row36653Orientation.signs box36653_9_gram195_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram195_right := by decide +kernel

private def box36653_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram195_left.bind (run row36653Orientation.signs 3 0x605265a8a285))).map Grid.toRows)
private def box36653_9_gram196_run0 : Option (Grid 11) := box36653_9_gram196_run0Rows.map Grid.ofRows
private theorem box36653_9_gram196_run0_eq : (box36653_9_gram195_left.bind (run row36653Orientation.signs 3 0x605265a8a285)) = box36653_9_gram196_run0 := by decide +kernel

private theorem box36653_9_gram196_run : box36653_9_gram195_left.bind (run row36653Orientation.signs 3 0x605265a8a285) = box36653_9_gram196_run0 :=
  box36653_9_gram196_run0_eq

private def box36653_9_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram196_run0 0 0 0 8 (22478031068008) false).map Grid.toRows)
private def box36653_9_gram196_left : Option (Grid 11) := box36653_9_gram196_leftRows.map Grid.ofRows
private theorem box36653_9_gram196_left_eq : splitChild? row36653Orientation.signs box36653_9_gram196_run0 0 0 0 8 (22478031068008) false = box36653_9_gram196_left := by decide +kernel

private def box36653_9_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram196_run0 0 0 0 8 (22478031068008) true).map Grid.toRows)
private def box36653_9_gram196_right : Option (Grid 11) := box36653_9_gram196_rightRows.map Grid.ofRows
private theorem box36653_9_gram196_right_eq : splitChild? row36653Orientation.signs box36653_9_gram196_run0 0 0 0 8 (22478031068008) true = box36653_9_gram196_right := by decide +kernel

private def box36653_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram196_left.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0655062a05260526520a6856083))).map Grid.toRows)
private def box36653_9_gram197_run0 : Option (Grid 11) := box36653_9_gram197_run0Rows.map Grid.ofRows
private theorem box36653_9_gram197_run0_eq : (box36653_9_gram196_left.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0655062a05260526520a6856083)) = box36653_9_gram197_run0 := by decide +kernel

private def box36653_9_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram197_run0.bind (run row36653Orientation.signs 3 0x541054a640a6))).map Grid.toRows)
private def box36653_9_gram197_run8 : Option (Grid 11) := box36653_9_gram197_run8Rows.map Grid.ofRows
private theorem box36653_9_gram197_run8_eq : (box36653_9_gram197_run0.bind (run row36653Orientation.signs 3 0x541054a640a6)) = box36653_9_gram197_run8 := by decide +kernel

private theorem box36653_9_gram197_run : box36653_9_gram196_left.bind (run row36653Orientation.signs 11 0x541054a640a6a685a0655062a05260526520a6856083) = box36653_9_gram197_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x541054a640a6a685a0655062a05260526520a6856083 box36653_9_gram197_run0_eq (box36653_9_gram197_run8_eq)

def box36653_9_gram197 : Tree 11 := .close 11 0x541054a640a6a685a0655062a05260526520a6856083
private theorem box36653_9_gram197_checked : box36653_9_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram196_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram197_run (by decide +kernel)

private def box36653_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram196_right.bind (run row36653Orientation.signs 8 0x64a8a685605265206052652060526520))).map Grid.toRows)
private def box36653_9_gram198_run0 : Option (Grid 11) := box36653_9_gram198_run0Rows.map Grid.ofRows
private theorem box36653_9_gram198_run0_eq : (box36653_9_gram196_right.bind (run row36653Orientation.signs 8 0x64a8a685605265206052652060526520)) = box36653_9_gram198_run0 := by decide +kernel

private theorem box36653_9_gram198_run : box36653_9_gram196_right.bind (run row36653Orientation.signs 8 0x64a8a685605265206052652060526520) = box36653_9_gram198_run0 :=
  box36653_9_gram198_run0_eq

private def box36653_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram198_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram198_left : Option (Grid 11) := box36653_9_gram198_leftRows.map Grid.ofRows
private theorem box36653_9_gram198_left_eq : splitChild? row36653Orientation.signs box36653_9_gram198_run0 0 0 0 5 (185942216481569) false = box36653_9_gram198_left := by decide +kernel

private def box36653_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram198_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram198_right : Option (Grid 11) := box36653_9_gram198_rightRows.map Grid.ofRows
private theorem box36653_9_gram198_right_eq : splitChild? row36653Orientation.signs box36653_9_gram198_run0 0 0 0 5 (185942216481569) true = box36653_9_gram198_right := by decide +kernel

private def box36653_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram198_left.bind (run row36653Orientation.signs 8 0x6184816261323261643143803120618461323261405131606120321064a8a6856184658260523180825081502150))).map Grid.toRows)
private def box36653_9_gram199_run0 : Option (Grid 11) := box36653_9_gram199_run0Rows.map Grid.ofRows
private theorem box36653_9_gram199_run0_eq : (box36653_9_gram198_left.bind (run row36653Orientation.signs 8 0x6184816261323261643143803120618461323261405131606120321064a8a6856184658260523180825081502150)) = box36653_9_gram199_run0 := by decide +kernel

private def box36653_9_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram199_run0.bind (run row36653Orientation.signs 8 0x6184816261323261643143803120618461323261405131606120321064a8))).map Grid.toRows)
private def box36653_9_gram199_run8 : Option (Grid 11) := box36653_9_gram199_run8Rows.map Grid.ofRows
private theorem box36653_9_gram199_run8_eq : (box36653_9_gram199_run0.bind (run row36653Orientation.signs 8 0x6184816261323261643143803120618461323261405131606120321064a8)) = box36653_9_gram199_run8 := by decide +kernel

private def box36653_9_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram199_run8.bind (run row36653Orientation.signs 7 0x6184816261323261643143803120))).map Grid.toRows)
private def box36653_9_gram199_run16 : Option (Grid 11) := box36653_9_gram199_run16Rows.map Grid.ofRows
private theorem box36653_9_gram199_run16_eq : (box36653_9_gram199_run8.bind (run row36653Orientation.signs 7 0x6184816261323261643143803120)) = box36653_9_gram199_run16 := by decide +kernel

private theorem box36653_9_gram199_run : box36653_9_gram198_left.bind (run row36653Orientation.signs 23 0x6184816261323261643143803120618461323261405131606120321064a8a6856184658260523180825081502150) = box36653_9_gram199_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6184816261323261643143803120618461323261405131606120321064a8a6856184658260523180825081502150 box36653_9_gram199_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6184816261323261643143803120618461323261405131606120321064a8 box36653_9_gram199_run8_eq (box36653_9_gram199_run16_eq))

def box36653_9_gram199 : Tree 11 := .close 23 0x6184816261323261643143803120618461323261405131606120321064a8a6856184658260523180825081502150
private theorem box36653_9_gram199_checked : box36653_9_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram198_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram199_run (by decide +kernel)

private def box36653_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram198_right.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a68560524051548082506520821064a8a685605240515480815021506520))).map Grid.toRows)
private def box36653_9_gram200_run0 : Option (Grid 11) := box36653_9_gram200_run0Rows.map Grid.ofRows
private theorem box36653_9_gram200_run0_eq : (box36653_9_gram198_right.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a68560524051548082506520821064a8a685605240515480815021506520)) = box36653_9_gram200_run0 := by decide +kernel

private def box36653_9_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram200_run0.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a685605240515480825065208210))).map Grid.toRows)
private def box36653_9_gram200_run8 : Option (Grid 11) := box36653_9_gram200_run8Rows.map Grid.ofRows
private theorem box36653_9_gram200_run8_eq : (box36653_9_gram200_run0.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a685605240515480825065208210)) = box36653_9_gram200_run8 := by decide +kernel

private def box36653_9_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram200_run8.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a386))).map Grid.toRows)
private def box36653_9_gram200_run16 : Option (Grid 11) := box36653_9_gram200_run16Rows.map Grid.ofRows
private theorem box36653_9_gram200_run16_eq : (box36653_9_gram200_run8.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a386)) = box36653_9_gram200_run16 := by decide +kernel

private def box36653_9_gram200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram200_run16.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286))).map Grid.toRows)
private def box36653_9_gram200_run24 : Option (Grid 11) := box36653_9_gram200_run24Rows.map Grid.ofRows
private theorem box36653_9_gram200_run24_eq : (box36653_9_gram200_run16.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286)) = box36653_9_gram200_run24 := by decide +kernel

private def box36653_9_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram200_run24.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a24210))).map Grid.toRows)
private def box36653_9_gram200_run32 : Option (Grid 11) := box36653_9_gram200_run32Rows.map Grid.ofRows
private theorem box36653_9_gram200_run32_eq : (box36653_9_gram200_run24.bind (run row36653Orientation.signs 8 0x8064605240516480652054104086608464a24210)) = box36653_9_gram200_run32 := by decide +kernel

private def box36653_9_gram200_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram200_run32.bind (run row36653Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box36653_9_gram200_run40 : Option (Grid 11) := box36653_9_gram200_run40Rows.map Grid.ofRows
private theorem box36653_9_gram200_run40_eq : (box36653_9_gram200_run32.bind (run row36653Orientation.signs 2 0x80646052)) = box36653_9_gram200_run40 := by decide +kernel

private theorem box36653_9_gram200_run : box36653_9_gram198_right.bind (run row36653Orientation.signs 42 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a68560524051548082506520821064a8a685605240515480815021506520) = box36653_9_gram200_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a68560524051548082506520821064a8a685605240515480815021506520 box36653_9_gram200_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a685605240515480825065208210 box36653_9_gram200_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a386 box36653_9_gram200_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286 box36653_9_gram200_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x8064605240516480652054104086608464a24210 box36653_9_gram200_run32_eq (box36653_9_gram200_run40_eq)))))

def box36653_9_gram200 : Tree 11 := .close 42 0x8064605240516480652054104086608464a2421040a64286a08364a2a0514051a1424286a685a15464a26052425154806520a3864286a68560524051548082506520821064a8a685605240515480815021506520
private theorem box36653_9_gram200_checked : box36653_9_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram198_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram200_run (by decide +kernel)

def box36653_9_gram198 : Tree 11 := .split 8 0x64a8a685605265206052652060526520 0 5 (185942216481569) box36653_9_gram199 box36653_9_gram200
private theorem box36653_9_gram198_checked : box36653_9_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram196_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram198_run box36653_9_gram198_left_eq box36653_9_gram198_right_eq box36653_9_gram199_checked box36653_9_gram200_checked

def box36653_9_gram196 : Tree 11 := .split 3 0x605265a8a285 0 8 (22478031068008) box36653_9_gram197 box36653_9_gram198
private theorem box36653_9_gram196_checked : box36653_9_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram195_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram196_run box36653_9_gram196_left_eq box36653_9_gram196_right_eq box36653_9_gram197_checked box36653_9_gram198_checked

private def box36653_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram195_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_9_gram201_run0 : Option (Grid 11) := box36653_9_gram201_run0Rows.map Grid.ofRows
private theorem box36653_9_gram201_run0_eq : (box36653_9_gram195_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_9_gram201_run0 := by decide +kernel

private theorem box36653_9_gram201_run : box36653_9_gram195_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_9_gram201_run0 :=
  box36653_9_gram201_run0_eq

private def box36653_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram201_run0 0 0 0 8 (22478031068008) false).map Grid.toRows)
private def box36653_9_gram201_left : Option (Grid 11) := box36653_9_gram201_leftRows.map Grid.ofRows
private theorem box36653_9_gram201_left_eq : splitChild? row36653Orientation.signs box36653_9_gram201_run0 0 0 0 8 (22478031068008) false = box36653_9_gram201_left := by decide +kernel

private def box36653_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram201_run0 0 0 0 8 (22478031068008) true).map Grid.toRows)
private def box36653_9_gram201_right : Option (Grid 11) := box36653_9_gram201_rightRows.map Grid.ofRows
private theorem box36653_9_gram201_right_eq : splitChild? row36653Orientation.signs box36653_9_gram201_run0 0 0 0 8 (22478031068008) true = box36653_9_gram201_right := by decide +kernel

private def box36653_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram201_left.bind (run row36653Orientation.signs 8 0x5042425140515041541054a642864086605264a0a680652060526520a685a0856083))).map Grid.toRows)
private def box36653_9_gram202_run0 : Option (Grid 11) := box36653_9_gram202_run0Rows.map Grid.ofRows
private theorem box36653_9_gram202_run0_eq : (box36653_9_gram201_left.bind (run row36653Orientation.signs 8 0x5042425140515041541054a642864086605264a0a680652060526520a685a0856083)) = box36653_9_gram202_run0 := by decide +kernel

private def box36653_9_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram202_run0.bind (run row36653Orientation.signs 8 0x5042425140515041541054a6428640866052))).map Grid.toRows)
private def box36653_9_gram202_run8 : Option (Grid 11) := box36653_9_gram202_run8Rows.map Grid.ofRows
private theorem box36653_9_gram202_run8_eq : (box36653_9_gram202_run0.bind (run row36653Orientation.signs 8 0x5042425140515041541054a6428640866052)) = box36653_9_gram202_run8 := by decide +kernel

private def box36653_9_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram202_run8.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_9_gram202_run16 : Option (Grid 11) := box36653_9_gram202_run16Rows.map Grid.ofRows
private theorem box36653_9_gram202_run16_eq : (box36653_9_gram202_run8.bind (run row36653Orientation.signs 1 0x5042)) = box36653_9_gram202_run16 := by decide +kernel

private theorem box36653_9_gram202_run : box36653_9_gram201_left.bind (run row36653Orientation.signs 17 0x5042425140515041541054a642864086605264a0a680652060526520a685a0856083) = box36653_9_gram202_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x5042425140515041541054a642864086605264a0a680652060526520a685a0856083 box36653_9_gram202_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x5042425140515041541054a6428640866052 box36653_9_gram202_run8_eq (box36653_9_gram202_run16_eq))

def box36653_9_gram202 : Tree 11 := .close 17 0x5042425140515041541054a642864086605264a0a680652060526520a685a0856083
private theorem box36653_9_gram202_checked : box36653_9_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram202_run (by decide +kernel)

private theorem box36653_9_gram203_run : box36653_9_gram201_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram201_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram201_right

private def box36653_9_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram201_right 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram203_left : Option (Grid 11) := box36653_9_gram203_leftRows.map Grid.ofRows
private theorem box36653_9_gram203_left_eq : splitChild? row36653Orientation.signs box36653_9_gram201_right 0 0 0 5 (185942216481569) false = box36653_9_gram203_left := by decide +kernel

private def box36653_9_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram201_right 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram203_right : Option (Grid 11) := box36653_9_gram203_rightRows.map Grid.ofRows
private theorem box36653_9_gram203_right_eq : splitChild? row36653Orientation.signs box36653_9_gram201_right 0 0 0 5 (185942216481569) true = box36653_9_gram203_right := by decide +kernel

private def box36653_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram203_left.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285a0856582a05240813180825081502150))).map Grid.toRows)
private def box36653_9_gram204_run0 : Option (Grid 11) := box36653_9_gram204_run0Rows.map Grid.ofRows
private theorem box36653_9_gram204_run0_eq : (box36653_9_gram203_left.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285a0856582a05240813180825081502150)) = box36653_9_gram204_run0 := by decide +kernel

private def box36653_9_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram204_run0.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285))).map Grid.toRows)
private def box36653_9_gram204_run8 : Option (Grid 11) := box36653_9_gram204_run8Rows.map Grid.ofRows
private theorem box36653_9_gram204_run8_eq : (box36653_9_gram204_run0.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285)) = box36653_9_gram204_run8 := by decide +kernel

private def box36653_9_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram204_run8.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a4))).map Grid.toRows)
private def box36653_9_gram204_run16 : Option (Grid 11) := box36653_9_gram204_run16Rows.map Grid.ofRows
private theorem box36653_9_gram204_run16_eq : (box36653_9_gram204_run8.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a4)) = box36653_9_gram204_run16 := by decide +kernel

private def box36653_9_gram204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram204_run16.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532))).map Grid.toRows)
private def box36653_9_gram204_run24 : Option (Grid 11) := box36653_9_gram204_run24Rows.map Grid.ofRows
private theorem box36653_9_gram204_run24_eq : (box36653_9_gram204_run16.bind (run row36653Orientation.signs 8 0x5210218681a561a5a685a1656184a16281626532)) = box36653_9_gram204_run24 := by decide +kernel

private def box36653_9_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram204_run24.bind (run row36653Orientation.signs 2 0x52102186))).map Grid.toRows)
private def box36653_9_gram204_run32 : Option (Grid 11) := box36653_9_gram204_run32Rows.map Grid.ofRows
private theorem box36653_9_gram204_run32_eq : (box36653_9_gram204_run24.bind (run row36653Orientation.signs 2 0x52102186)) = box36653_9_gram204_run32 := by decide +kernel

private theorem box36653_9_gram204_run : box36653_9_gram203_left.bind (run row36653Orientation.signs 34 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285a0856582a05240813180825081502150) = box36653_9_gram204_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285a0856582a05240813180825081502150 box36653_9_gram204_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285 box36653_9_gram204_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a4 box36653_9_gram204_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5210218681a561a5a685a1656184a16281626532 box36653_9_gram204_run24_eq (box36653_9_gram204_run32_eq))))

def box36653_9_gram204 : Tree 11 := .close 34 0x5210218681a561a5a685a1656184a16281626532613264a0a680a180612053a8a36560a46184605264a0538053103210a685a285a0856582a05240813180825081502150
private theorem box36653_9_gram204_checked : box36653_9_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram203_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram204_run (by decide +kernel)

private def box36653_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram203_right.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8a386a685a28565823180825081502150))).map Grid.toRows)
private def box36653_9_gram205_run0 : Option (Grid 11) := box36653_9_gram205_run0Rows.map Grid.ofRows
private theorem box36653_9_gram205_run0_eq : (box36653_9_gram203_right.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8a386a685a28565823180825081502150)) = box36653_9_gram205_run0 := by decide +kernel

private def box36653_9_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram205_run0.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8))).map Grid.toRows)
private def box36653_9_gram205_run8 : Option (Grid 11) := box36653_9_gram205_run8Rows.map Grid.ofRows
private theorem box36653_9_gram205_run8_eq : (box36653_9_gram205_run0.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8)) = box36653_9_gram205_run8 := by decide +kernel

private def box36653_9_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram205_run8.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a365))).map Grid.toRows)
private def box36653_9_gram205_run16 : Option (Grid 11) := box36653_9_gram205_run16Rows.map Grid.ofRows
private theorem box36653_9_gram205_run16_eq : (box36653_9_gram205_run8.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a365)) = box36653_9_gram205_run16 := by decide +kernel

private def box36653_9_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram205_run16.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180))).map Grid.toRows)
private def box36653_9_gram205_run24 : Option (Grid 11) := box36653_9_gram205_run24Rows.map Grid.ofRows
private theorem box36653_9_gram205_run24_eq : (box36653_9_gram205_run16.bind (run row36653Orientation.signs 8 0x106331626132603232613210618461a2a16281623162a180)) = box36653_9_gram205_run24 := by decide +kernel

private def box36653_9_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram205_run24.bind (run row36653Orientation.signs 4 0x1063316261326032))).map Grid.toRows)
private def box36653_9_gram205_run32 : Option (Grid 11) := box36653_9_gram205_run32Rows.map Grid.ofRows
private theorem box36653_9_gram205_run32_eq : (box36653_9_gram205_run24.bind (run row36653Orientation.signs 4 0x1063316261326032)) = box36653_9_gram205_run32 := by decide +kernel

private theorem box36653_9_gram205_run : box36653_9_gram203_right.bind (run row36653Orientation.signs 36 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8a386a685a28565823180825081502150) = box36653_9_gram205_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8a386a685a28565823180825081502150 box36653_9_gram205_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8 box36653_9_gram205_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a365 box36653_9_gram205_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x106331626132603232613210618461a2a16281623162a180 box36653_9_gram205_run24_eq (box36653_9_gram205_run32_eq))))

def box36653_9_gram205 : Tree 11 := .close 36 0x106331626132603232613210618461a2a16281623162a180612060a46184a083816264a0a085a3656184a0836152a05260525310321064a8a386a685a28565823180825081502150
private theorem box36653_9_gram205_checked : box36653_9_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram203_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram205_run (by decide +kernel)

def box36653_9_gram203 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram204 box36653_9_gram205
private theorem box36653_9_gram203_checked : box36653_9_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram201_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram203_run box36653_9_gram203_left_eq box36653_9_gram203_right_eq box36653_9_gram204_checked box36653_9_gram205_checked

def box36653_9_gram201 : Tree 11 := .split 3 0xa052a2858250 0 8 (22478031068008) box36653_9_gram202 box36653_9_gram203
private theorem box36653_9_gram201_checked : box36653_9_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram195_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram201_run box36653_9_gram201_left_eq box36653_9_gram201_right_eq box36653_9_gram202_checked box36653_9_gram203_checked

def box36653_9_gram195 : Tree 11 := .split 1 0x2150 5 8 (-123071375937893) box36653_9_gram196 box36653_9_gram201
private theorem box36653_9_gram195_checked : box36653_9_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram187_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram195_run box36653_9_gram195_left_eq box36653_9_gram195_right_eq box36653_9_gram196_checked box36653_9_gram201_checked

def box36653_9_gram187 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram188 box36653_9_gram195
private theorem box36653_9_gram187_checked : box36653_9_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram183_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram187_run box36653_9_gram187_left_eq box36653_9_gram187_right_eq box36653_9_gram188_checked box36653_9_gram195_checked

def box36653_9_gram183 : Tree 11 := .split 1 0xa083 5 8 (-148219712155364) box36653_9_gram184 box36653_9_gram187
theorem box36653_9_gram183_checked : box36653_9_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram182_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram183_run box36653_9_gram183_left_eq box36653_9_gram183_right_eq box36653_9_gram184_checked box36653_9_gram187_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
