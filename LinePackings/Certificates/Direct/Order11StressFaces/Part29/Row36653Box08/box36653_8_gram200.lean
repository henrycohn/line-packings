module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram178_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram200_run0 : Option (Grid 11) := box36653_8_gram200_run0Rows.map Grid.ofRows
private theorem box36653_8_gram200_run0_eq : (box36653_8_gram178_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram200_run0 := by decide +kernel

private theorem box36653_8_gram200_run : box36653_8_gram178_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram200_run0 :=
  box36653_8_gram200_run0_eq

private def box36653_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram200_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram200_left : Option (Grid 11) := box36653_8_gram200_leftRows.map Grid.ofRows
private theorem box36653_8_gram200_left_eq : splitChild? row36653Orientation.signs box36653_8_gram200_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram200_left := by decide +kernel

private def box36653_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram200_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram200_right : Option (Grid 11) := box36653_8_gram200_rightRows.map Grid.ofRows
private theorem box36653_8_gram200_right_eq : splitChild? row36653Orientation.signs box36653_8_gram200_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram200_right := by decide +kernel

private def box36653_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram200_left.bind (run row36653Orientation.signs 8 0x618460524051318065a854a882a581a5))).map Grid.toRows)
private def box36653_8_gram201_run0 : Option (Grid 11) := box36653_8_gram201_run0Rows.map Grid.ofRows
private theorem box36653_8_gram201_run0_eq : (box36653_8_gram200_left.bind (run row36653Orientation.signs 8 0x618460524051318065a854a882a581a5)) = box36653_8_gram201_run0 := by decide +kernel

private theorem box36653_8_gram201_run : box36653_8_gram200_left.bind (run row36653Orientation.signs 8 0x618460524051318065a854a882a581a5) = box36653_8_gram201_run0 :=
  box36653_8_gram201_run0_eq

private def box36653_8_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram201_run0 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram201_left : Option (Grid 11) := box36653_8_gram201_leftRows.map Grid.ofRows
private theorem box36653_8_gram201_left_eq : splitChild? row36653Orientation.signs box36653_8_gram201_run0 0 0 0 5 (172840822932959) false = box36653_8_gram201_left := by decide +kernel

private def box36653_8_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram201_run0 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram201_right : Option (Grid 11) := box36653_8_gram201_rightRows.map Grid.ofRows
private theorem box36653_8_gram201_right_eq : splitChild? row36653Orientation.signs box36653_8_gram201_run0 0 0 0 5 (172840822932959) true = box36653_8_gram201_right := by decide +kernel

private def box36653_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram201_left.bind (run row36653Orientation.signs 8 0x64a0a685a0526052316065206120a2856052652060522150))).map Grid.toRows)
private def box36653_8_gram202_run0 : Option (Grid 11) := box36653_8_gram202_run0Rows.map Grid.ofRows
private theorem box36653_8_gram202_run0_eq : (box36653_8_gram201_left.bind (run row36653Orientation.signs 8 0x64a0a685a0526052316065206120a2856052652060522150)) = box36653_8_gram202_run0 := by decide +kernel

private def box36653_8_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram202_run0.bind (run row36653Orientation.signs 4 0x64a0a685a0526052))).map Grid.toRows)
private def box36653_8_gram202_run8 : Option (Grid 11) := box36653_8_gram202_run8Rows.map Grid.ofRows
private theorem box36653_8_gram202_run8_eq : (box36653_8_gram202_run0.bind (run row36653Orientation.signs 4 0x64a0a685a0526052)) = box36653_8_gram202_run8 := by decide +kernel

private theorem box36653_8_gram202_run : box36653_8_gram201_left.bind (run row36653Orientation.signs 12 0x64a0a685a0526052316065206120a2856052652060522150) = box36653_8_gram202_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a0a685a0526052316065206120a2856052652060522150 box36653_8_gram202_run0_eq (box36653_8_gram202_run8_eq)

private def box36653_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram202_run8 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram202_left : Option (Grid 11) := box36653_8_gram202_leftRows.map Grid.ofRows
private theorem box36653_8_gram202_left_eq : splitChild? row36653Orientation.signs box36653_8_gram202_run8 0 0 0 8 (71858036567557) false = box36653_8_gram202_left := by decide +kernel

private def box36653_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram202_run8 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram202_right : Option (Grid 11) := box36653_8_gram202_rightRows.map Grid.ofRows
private theorem box36653_8_gram202_right_eq : splitChild? row36653Orientation.signs box36653_8_gram202_run8 0 0 0 8 (71858036567557) true = box36653_8_gram202_right := by decide +kernel

private def box36653_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram202_left.bind (run row36653Orientation.signs 5 0x64316480438061803180))).map Grid.toRows)
private def box36653_8_gram203_run0 : Option (Grid 11) := box36653_8_gram203_run0Rows.map Grid.ofRows
private theorem box36653_8_gram203_run0_eq : (box36653_8_gram202_left.bind (run row36653Orientation.signs 5 0x64316480438061803180)) = box36653_8_gram203_run0 := by decide +kernel

private theorem box36653_8_gram203_run : box36653_8_gram202_left.bind (run row36653Orientation.signs 5 0x64316480438061803180) = box36653_8_gram203_run0 :=
  box36653_8_gram203_run0_eq

def box36653_8_gram203 : Tree 11 := .close 5 0x64316480438061803180
private theorem box36653_8_gram203_checked : box36653_8_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram202_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram203_run (by decide +kernel)

private def box36653_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram202_right.bind (run row36653Orientation.signs 5 0x40866431438031808150))).map Grid.toRows)
private def box36653_8_gram204_run0 : Option (Grid 11) := box36653_8_gram204_run0Rows.map Grid.ofRows
private theorem box36653_8_gram204_run0_eq : (box36653_8_gram202_right.bind (run row36653Orientation.signs 5 0x40866431438031808150)) = box36653_8_gram204_run0 := by decide +kernel

private theorem box36653_8_gram204_run : box36653_8_gram202_right.bind (run row36653Orientation.signs 5 0x40866431438031808150) = box36653_8_gram204_run0 :=
  box36653_8_gram204_run0_eq

def box36653_8_gram204 : Tree 11 := .close 5 0x40866431438031808150
private theorem box36653_8_gram204_checked : box36653_8_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram204_run (by decide +kernel)

def box36653_8_gram202 : Tree 11 := .split 12 0x64a0a685a0526052316065206120a2856052652060522150 0 8 (71858036567557) box36653_8_gram203 box36653_8_gram204
private theorem box36653_8_gram202_checked : box36653_8_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram201_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram202_run box36653_8_gram202_left_eq box36653_8_gram202_right_eq box36653_8_gram203_checked box36653_8_gram204_checked

private def box36653_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram201_right.bind (run row36653Orientation.signs 8 0x5041408664536052548043805360652040856052405165205310))).map Grid.toRows)
private def box36653_8_gram205_run0 : Option (Grid 11) := box36653_8_gram205_run0Rows.map Grid.ofRows
private theorem box36653_8_gram205_run0_eq : (box36653_8_gram201_right.bind (run row36653Orientation.signs 8 0x5041408664536052548043805360652040856052405165205310)) = box36653_8_gram205_run0 := by decide +kernel

private def box36653_8_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram205_run0.bind (run row36653Orientation.signs 5 0x50414086645360525480))).map Grid.toRows)
private def box36653_8_gram205_run8 : Option (Grid 11) := box36653_8_gram205_run8Rows.map Grid.ofRows
private theorem box36653_8_gram205_run8_eq : (box36653_8_gram205_run0.bind (run row36653Orientation.signs 5 0x50414086645360525480)) = box36653_8_gram205_run8 := by decide +kernel

private theorem box36653_8_gram205_run : box36653_8_gram201_right.bind (run row36653Orientation.signs 13 0x5041408664536052548043805360652040856052405165205310) = box36653_8_gram205_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5041408664536052548043805360652040856052405165205310 box36653_8_gram205_run0_eq (box36653_8_gram205_run8_eq)

def box36653_8_gram205 : Tree 11 := .close 13 0x5041408664536052548043805360652040856052405165205310
private theorem box36653_8_gram205_checked : box36653_8_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram201_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram205_run (by decide +kernel)

def box36653_8_gram201 : Tree 11 := .split 8 0x618460524051318065a854a882a581a5 0 5 (172840822932959) box36653_8_gram202 box36653_8_gram205
private theorem box36653_8_gram201_checked : box36653_8_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram201_run box36653_8_gram201_left_eq box36653_8_gram201_right_eq box36653_8_gram202_checked box36653_8_gram205_checked

private theorem box36653_8_gram206_run : box36653_8_gram200_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram200_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram200_right

private def box36653_8_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram200_right 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram206_left : Option (Grid 11) := box36653_8_gram206_leftRows.map Grid.ofRows
private theorem box36653_8_gram206_left_eq : splitChild? row36653Orientation.signs box36653_8_gram200_right 0 0 0 5 (172840822932959) false = box36653_8_gram206_left := by decide +kernel

private def box36653_8_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram200_right 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram206_right : Option (Grid 11) := box36653_8_gram206_rightRows.map Grid.ofRows
private theorem box36653_8_gram206_right_eq : splitChild? row36653Orientation.signs box36653_8_gram200_right 0 0 0 5 (172840822932959) true = box36653_8_gram206_right := by decide +kernel

private def box36653_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram206_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram207_run0 : Option (Grid 11) := box36653_8_gram207_run0Rows.map Grid.ofRows
private theorem box36653_8_gram207_run0_eq : (box36653_8_gram206_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram207_run0 := by decide +kernel

private theorem box36653_8_gram207_run : box36653_8_gram206_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram207_run0 :=
  box36653_8_gram207_run0_eq

private def box36653_8_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram207_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram207_left : Option (Grid 11) := box36653_8_gram207_leftRows.map Grid.ofRows
private theorem box36653_8_gram207_left_eq : splitChild? row36653Orientation.signs box36653_8_gram207_run0 0 0 0 8 (71858036567557) false = box36653_8_gram207_left := by decide +kernel

private def box36653_8_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram207_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram207_right : Option (Grid 11) := box36653_8_gram207_rightRows.map Grid.ofRows
private theorem box36653_8_gram207_right_eq : splitChild? row36653Orientation.signs box36653_8_gram207_run0 0 0 0 8 (71858036567557) true = box36653_8_gram207_right := by decide +kernel

private def box36653_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram207_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram208_run0 : Option (Grid 11) := box36653_8_gram208_run0Rows.map Grid.ofRows
private theorem box36653_8_gram208_run0_eq : (box36653_8_gram207_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram208_run0 := by decide +kernel

private theorem box36653_8_gram208_run : box36653_8_gram207_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram208_run0 :=
  box36653_8_gram208_run0_eq

private def box36653_8_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram208_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram208_left : Option (Grid 11) := box36653_8_gram208_leftRows.map Grid.ofRows
private theorem box36653_8_gram208_left_eq : splitChild? row36653Orientation.signs box36653_8_gram208_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram208_left := by decide +kernel

private def box36653_8_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram208_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram208_right : Option (Grid 11) := box36653_8_gram208_rightRows.map Grid.ofRows
private theorem box36653_8_gram208_right_eq : splitChild? row36653Orientation.signs box36653_8_gram208_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram208_right := by decide +kernel

private def box36653_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram208_left.bind (run row36653Orientation.signs 8 0x64a0405154806120a685652060526520a052605265a8a285))).map Grid.toRows)
private def box36653_8_gram209_run0 : Option (Grid 11) := box36653_8_gram209_run0Rows.map Grid.ofRows
private theorem box36653_8_gram209_run0_eq : (box36653_8_gram208_left.bind (run row36653Orientation.signs 8 0x64a0405154806120a685652060526520a052605265a8a285)) = box36653_8_gram209_run0 := by decide +kernel

private def box36653_8_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram209_run0.bind (run row36653Orientation.signs 4 0x64a0405154806120))).map Grid.toRows)
private def box36653_8_gram209_run8 : Option (Grid 11) := box36653_8_gram209_run8Rows.map Grid.ofRows
private theorem box36653_8_gram209_run8_eq : (box36653_8_gram209_run0.bind (run row36653Orientation.signs 4 0x64a0405154806120)) = box36653_8_gram209_run8 := by decide +kernel

private theorem box36653_8_gram209_run : box36653_8_gram208_left.bind (run row36653Orientation.signs 12 0x64a0405154806120a685652060526520a052605265a8a285) = box36653_8_gram209_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a0405154806120a685652060526520a052605265a8a285 box36653_8_gram209_run0_eq (box36653_8_gram209_run8_eq)

private def box36653_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram209_run8 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram209_left : Option (Grid 11) := box36653_8_gram209_leftRows.map Grid.ofRows
private theorem box36653_8_gram209_left_eq : splitChild? row36653Orientation.signs box36653_8_gram209_run8 0 0 0 5 (160217974637284) false = box36653_8_gram209_left := by decide +kernel

private def box36653_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram209_run8 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram209_right : Option (Grid 11) := box36653_8_gram209_rightRows.map Grid.ofRows
private theorem box36653_8_gram209_right_eq : splitChild? row36653Orientation.signs box36653_8_gram209_run8 0 0 0 5 (160217974637284) true = box36653_8_gram209_right := by decide +kernel

private def box36653_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram209_left.bind (run row36653Orientation.signs 8 0x4086605240516431548043803160652061206510618460523180815021506520))).map Grid.toRows)
private def box36653_8_gram210_run0 : Option (Grid 11) := box36653_8_gram210_run0Rows.map Grid.ofRows
private theorem box36653_8_gram210_run0_eq : (box36653_8_gram209_left.bind (run row36653Orientation.signs 8 0x4086605240516431548043803160652061206510618460523180815021506520)) = box36653_8_gram210_run0 := by decide +kernel

private def box36653_8_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram210_run0.bind (run row36653Orientation.signs 8 0x40866052405164315480438031606520))).map Grid.toRows)
private def box36653_8_gram210_run8 : Option (Grid 11) := box36653_8_gram210_run8Rows.map Grid.ofRows
private theorem box36653_8_gram210_run8_eq : (box36653_8_gram210_run0.bind (run row36653Orientation.signs 8 0x40866052405164315480438031606520)) = box36653_8_gram210_run8 := by decide +kernel

private theorem box36653_8_gram210_run : box36653_8_gram209_left.bind (run row36653Orientation.signs 16 0x4086605240516431548043803160652061206510618460523180815021506520) = box36653_8_gram210_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4086605240516431548043803160652061206510618460523180815021506520 box36653_8_gram210_run0_eq (box36653_8_gram210_run8_eq)

def box36653_8_gram210 : Tree 11 := .close 16 0x4086605240516431548043803160652061206510618460523180815021506520
private theorem box36653_8_gram210_checked : box36653_8_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram209_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram210_run (by decide +kernel)

private def box36653_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram209_right.bind (run row36653Orientation.signs 8 0x40866052405164314380618031606520651060526520612065106184605254803180815021506520))).map Grid.toRows)
private def box36653_8_gram211_run0 : Option (Grid 11) := box36653_8_gram211_run0Rows.map Grid.ofRows
private theorem box36653_8_gram211_run0_eq : (box36653_8_gram209_right.bind (run row36653Orientation.signs 8 0x40866052405164314380618031606520651060526520612065106184605254803180815021506520)) = box36653_8_gram211_run0 := by decide +kernel

private def box36653_8_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram211_run0.bind (run row36653Orientation.signs 8 0x408660524051643143806180316065206510605265206120))).map Grid.toRows)
private def box36653_8_gram211_run8 : Option (Grid 11) := box36653_8_gram211_run8Rows.map Grid.ofRows
private theorem box36653_8_gram211_run8_eq : (box36653_8_gram211_run0.bind (run row36653Orientation.signs 8 0x408660524051643143806180316065206510605265206120)) = box36653_8_gram211_run8 := by decide +kernel

private def box36653_8_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram211_run8.bind (run row36653Orientation.signs 4 0x4086605240516431))).map Grid.toRows)
private def box36653_8_gram211_run16 : Option (Grid 11) := box36653_8_gram211_run16Rows.map Grid.ofRows
private theorem box36653_8_gram211_run16_eq : (box36653_8_gram211_run8.bind (run row36653Orientation.signs 4 0x4086605240516431)) = box36653_8_gram211_run16 := by decide +kernel

private theorem box36653_8_gram211_run : box36653_8_gram209_right.bind (run row36653Orientation.signs 20 0x40866052405164314380618031606520651060526520612065106184605254803180815021506520) = box36653_8_gram211_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x40866052405164314380618031606520651060526520612065106184605254803180815021506520 box36653_8_gram211_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x408660524051643143806180316065206510605265206120 box36653_8_gram211_run8_eq (box36653_8_gram211_run16_eq))

def box36653_8_gram211 : Tree 11 := .close 20 0x40866052405164314380618031606520651060526520612065106184605254803180815021506520
private theorem box36653_8_gram211_checked : box36653_8_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram209_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram211_run (by decide +kernel)

def box36653_8_gram209 : Tree 11 := .split 12 0x64a0405154806120a685652060526520a052605265a8a285 0 5 (160217974637284) box36653_8_gram210 box36653_8_gram211
private theorem box36653_8_gram209_checked : box36653_8_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram208_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram209_run box36653_8_gram209_left_eq box36653_8_gram209_right_eq box36653_8_gram210_checked box36653_8_gram211_checked

private def box36653_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram208_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_8_gram212_run0 : Option (Grid 11) := box36653_8_gram212_run0Rows.map Grid.ofRows
private theorem box36653_8_gram212_run0_eq : (box36653_8_gram208_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_8_gram212_run0 := by decide +kernel

private theorem box36653_8_gram212_run : box36653_8_gram208_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_8_gram212_run0 :=
  box36653_8_gram212_run0_eq

private def box36653_8_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram212_run0 0 0 5 8 (-109726581454584) false).map Grid.toRows)
private def box36653_8_gram212_left : Option (Grid 11) := box36653_8_gram212_leftRows.map Grid.ofRows
private theorem box36653_8_gram212_left_eq : splitChild? row36653Orientation.signs box36653_8_gram212_run0 0 0 5 8 (-109726581454584) false = box36653_8_gram212_left := by decide +kernel

private def box36653_8_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram212_run0 0 0 5 8 (-109726581454584) true).map Grid.toRows)
private def box36653_8_gram212_right : Option (Grid 11) := box36653_8_gram212_rightRows.map Grid.ofRows
private theorem box36653_8_gram212_right_eq : splitChild? row36653Orientation.signs box36653_8_gram212_run0 0 0 5 8 (-109726581454584) true = box36653_8_gram212_right := by decide +kernel

private def box36653_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram212_left.bind (run row36653Orientation.signs 8 0x53a8a350a68553805310a0856582318082508150))).map Grid.toRows)
private def box36653_8_gram213_run0 : Option (Grid 11) := box36653_8_gram213_run0Rows.map Grid.ofRows
private theorem box36653_8_gram213_run0_eq : (box36653_8_gram212_left.bind (run row36653Orientation.signs 8 0x53a8a350a68553805310a0856582318082508150)) = box36653_8_gram213_run0 := by decide +kernel

private def box36653_8_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram213_run0.bind (run row36653Orientation.signs 2 0x53a8a350))).map Grid.toRows)
private def box36653_8_gram213_run8 : Option (Grid 11) := box36653_8_gram213_run8Rows.map Grid.ofRows
private theorem box36653_8_gram213_run8_eq : (box36653_8_gram213_run0.bind (run row36653Orientation.signs 2 0x53a8a350)) = box36653_8_gram213_run8 := by decide +kernel

private theorem box36653_8_gram213_run : box36653_8_gram212_left.bind (run row36653Orientation.signs 10 0x53a8a350a68553805310a0856582318082508150) = box36653_8_gram213_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a350a68553805310a0856582318082508150 box36653_8_gram213_run0_eq (box36653_8_gram213_run8_eq)

private def box36653_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram213_run8 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram213_left : Option (Grid 11) := box36653_8_gram213_leftRows.map Grid.ofRows
private theorem box36653_8_gram213_left_eq : splitChild? row36653Orientation.signs box36653_8_gram213_run8 0 0 0 5 (160217974637284) false = box36653_8_gram213_left := by decide +kernel

private def box36653_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram213_run8 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram213_right : Option (Grid 11) := box36653_8_gram213_rightRows.map Grid.ofRows
private theorem box36653_8_gram213_right_eq : splitChild? row36653Orientation.signs box36653_8_gram213_run8 0 0 0 5 (160217974637284) true = box36653_8_gram213_right := by decide +kernel

private def box36653_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram213_left.bind (run row36653Orientation.signs 5 0x53a8a365658253808250))).map Grid.toRows)
private def box36653_8_gram214_run0 : Option (Grid 11) := box36653_8_gram214_run0Rows.map Grid.ofRows
private theorem box36653_8_gram214_run0_eq : (box36653_8_gram213_left.bind (run row36653Orientation.signs 5 0x53a8a365658253808250)) = box36653_8_gram214_run0 := by decide +kernel

private theorem box36653_8_gram214_run : box36653_8_gram213_left.bind (run row36653Orientation.signs 5 0x53a8a365658253808250) = box36653_8_gram214_run0 :=
  box36653_8_gram214_run0_eq

def box36653_8_gram214 : Tree 11 := .close 5 0x53a8a365658253808250
private theorem box36653_8_gram214_checked : box36653_8_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram213_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram214_run (by decide +kernel)

private def box36653_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram213_right.bind (run row36653Orientation.signs 5 0x853053a8a36565828250))).map Grid.toRows)
private def box36653_8_gram215_run0 : Option (Grid 11) := box36653_8_gram215_run0Rows.map Grid.ofRows
private theorem box36653_8_gram215_run0_eq : (box36653_8_gram213_right.bind (run row36653Orientation.signs 5 0x853053a8a36565828250)) = box36653_8_gram215_run0 := by decide +kernel

private theorem box36653_8_gram215_run : box36653_8_gram213_right.bind (run row36653Orientation.signs 5 0x853053a8a36565828250) = box36653_8_gram215_run0 :=
  box36653_8_gram215_run0_eq

def box36653_8_gram215 : Tree 11 := .close 5 0x853053a8a36565828250
private theorem box36653_8_gram215_checked : box36653_8_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram213_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram215_run (by decide +kernel)

def box36653_8_gram213 : Tree 11 := .split 10 0x53a8a350a68553805310a0856582318082508150 0 5 (160217974637284) box36653_8_gram214 box36653_8_gram215
private theorem box36653_8_gram213_checked : box36653_8_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram212_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram213_run box36653_8_gram213_left_eq box36653_8_gram213_right_eq box36653_8_gram214_checked box36653_8_gram215_checked

private def box36653_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram212_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_8_gram216_run0 : Option (Grid 11) := box36653_8_gram216_run0Rows.map Grid.ofRows
private theorem box36653_8_gram216_run0_eq : (box36653_8_gram212_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_8_gram216_run0 := by decide +kernel

private theorem box36653_8_gram216_run : box36653_8_gram212_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_8_gram216_run0 :=
  box36653_8_gram216_run0_eq

def box36653_8_gram216 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_8_gram216_checked : box36653_8_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram212_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram216_run (by decide +kernel)

def box36653_8_gram212 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-109726581454584) box36653_8_gram213 box36653_8_gram216
private theorem box36653_8_gram212_checked : box36653_8_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram208_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram212_run box36653_8_gram212_left_eq box36653_8_gram212_right_eq box36653_8_gram213_checked box36653_8_gram216_checked

def box36653_8_gram208 : Tree 11 := .split 1 0xa083 5 8 (-122349429750259) box36653_8_gram209 box36653_8_gram212
private theorem box36653_8_gram208_checked : box36653_8_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram208_run box36653_8_gram208_left_eq box36653_8_gram208_right_eq box36653_8_gram209_checked box36653_8_gram212_checked

private theorem box36653_8_gram217_run : box36653_8_gram207_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram207_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram207_right

private def box36653_8_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram207_right 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram217_left : Option (Grid 11) := box36653_8_gram217_leftRows.map Grid.ofRows
private theorem box36653_8_gram217_left_eq : splitChild? row36653Orientation.signs box36653_8_gram207_right 0 0 5 8 (-122349429750259) false = box36653_8_gram217_left := by decide +kernel

private def box36653_8_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram207_right 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram217_right : Option (Grid 11) := box36653_8_gram217_rightRows.map Grid.ofRows
private theorem box36653_8_gram217_right_eq : splitChild? row36653Orientation.signs box36653_8_gram207_right 0 0 5 8 (-122349429750259) true = box36653_8_gram217_right := by decide +kernel

private def box36653_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram217_left.bind (run row36653Orientation.signs 8 0xa685652061206052405154806520a052605265a8a285))).map Grid.toRows)
private def box36653_8_gram218_run0 : Option (Grid 11) := box36653_8_gram218_run0Rows.map Grid.ofRows
private theorem box36653_8_gram218_run0_eq : (box36653_8_gram217_left.bind (run row36653Orientation.signs 8 0xa685652061206052405154806520a052605265a8a285)) = box36653_8_gram218_run0 := by decide +kernel

private def box36653_8_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram218_run0.bind (run row36653Orientation.signs 3 0xa68565206120))).map Grid.toRows)
private def box36653_8_gram218_run8 : Option (Grid 11) := box36653_8_gram218_run8Rows.map Grid.ofRows
private theorem box36653_8_gram218_run8_eq : (box36653_8_gram218_run0.bind (run row36653Orientation.signs 3 0xa68565206120)) = box36653_8_gram218_run8 := by decide +kernel

private theorem box36653_8_gram218_run : box36653_8_gram217_left.bind (run row36653Orientation.signs 11 0xa685652061206052405154806520a052605265a8a285) = box36653_8_gram218_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa685652061206052405154806520a052605265a8a285 box36653_8_gram218_run0_eq (box36653_8_gram218_run8_eq)

private def box36653_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram218_run8 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram218_left : Option (Grid 11) := box36653_8_gram218_leftRows.map Grid.ofRows
private theorem box36653_8_gram218_left_eq : splitChild? row36653Orientation.signs box36653_8_gram218_run8 0 0 0 8 (84480884863232) false = box36653_8_gram218_left := by decide +kernel

private def box36653_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram218_run8 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram218_right : Option (Grid 11) := box36653_8_gram218_rightRows.map Grid.ofRows
private theorem box36653_8_gram218_right_eq : splitChild? row36653Orientation.signs box36653_8_gram218_run8 0 0 0 8 (84480884863232) true = box36653_8_gram218_right := by decide +kernel

private def box36653_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram218_left.bind (run row36653Orientation.signs 8 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a6436052438065a8a364a643405154804380))).map Grid.toRows)
private def box36653_8_gram219_run0 : Option (Grid 11) := box36653_8_gram219_run0Rows.map Grid.ofRows
private theorem box36653_8_gram219_run0_eq : (box36653_8_gram218_left.bind (run row36653Orientation.signs 8 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a6436052438065a8a364a643405154804380)) = box36653_8_gram219_run0 := by decide +kernel

private def box36653_8_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram219_run0.bind (run row36653Orientation.signs 8 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a643))).map Grid.toRows)
private def box36653_8_gram219_run8 : Option (Grid 11) := box36653_8_gram219_run8Rows.map Grid.ofRows
private theorem box36653_8_gram219_run8_eq : (box36653_8_gram219_run0.bind (run row36653Orientation.signs 8 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a643)) = box36653_8_gram219_run8 := by decide +kernel

private def box36653_8_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram219_run8.bind (run row36653Orientation.signs 8 0x806460525041648065a84086a6436052))).map Grid.toRows)
private def box36653_8_gram219_run16 : Option (Grid 11) := box36653_8_gram219_run16Rows.map Grid.ofRows
private theorem box36653_8_gram219_run16_eq : (box36653_8_gram219_run8.bind (run row36653Orientation.signs 8 0x806460525041648065a84086a6436052)) = box36653_8_gram219_run16 := by decide +kernel

private theorem box36653_8_gram219_run : box36653_8_gram218_left.bind (run row36653Orientation.signs 24 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a6436052438065a8a364a643405154804380) = box36653_8_gram219_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a6436052438065a8a364a643405154804380 box36653_8_gram219_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a643 box36653_8_gram219_run8_eq (box36653_8_gram219_run16_eq))

def box36653_8_gram219 : Tree 11 := .close 24 0x806460525041648065a84086a643605264a04380652065a840a6a685a083a6436052438065a8a364a643405154804380
private theorem box36653_8_gram219_checked : box36653_8_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram218_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram219_run (by decide +kernel)

private def box36653_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram218_right.bind (run row36653Orientation.signs 8 0x40866052643165a86184a64364a0438031808150))).map Grid.toRows)
private def box36653_8_gram220_run0 : Option (Grid 11) := box36653_8_gram220_run0Rows.map Grid.ofRows
private theorem box36653_8_gram220_run0_eq : (box36653_8_gram218_right.bind (run row36653Orientation.signs 8 0x40866052643165a86184a64364a0438031808150)) = box36653_8_gram220_run0 := by decide +kernel

private def box36653_8_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram220_run0.bind (run row36653Orientation.signs 2 0x40866052))).map Grid.toRows)
private def box36653_8_gram220_run8 : Option (Grid 11) := box36653_8_gram220_run8Rows.map Grid.ofRows
private theorem box36653_8_gram220_run8_eq : (box36653_8_gram220_run0.bind (run row36653Orientation.signs 2 0x40866052)) = box36653_8_gram220_run8 := by decide +kernel

private theorem box36653_8_gram220_run : box36653_8_gram218_right.bind (run row36653Orientation.signs 10 0x40866052643165a86184a64364a0438031808150) = box36653_8_gram220_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x40866052643165a86184a64364a0438031808150 box36653_8_gram220_run0_eq (box36653_8_gram220_run8_eq)

def box36653_8_gram220 : Tree 11 := .close 10 0x40866052643165a86184a64364a0438031808150
private theorem box36653_8_gram220_checked : box36653_8_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram218_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram220_run (by decide +kernel)

def box36653_8_gram218 : Tree 11 := .split 11 0xa685652061206052405154806520a052605265a8a285 0 8 (84480884863232) box36653_8_gram219 box36653_8_gram220
private theorem box36653_8_gram218_checked : box36653_8_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram217_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram218_run box36653_8_gram218_left_eq box36653_8_gram218_right_eq box36653_8_gram219_checked box36653_8_gram220_checked

private theorem box36653_8_gram221_run : box36653_8_gram217_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram217_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram217_right

private def box36653_8_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram217_right 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram221_left : Option (Grid 11) := box36653_8_gram221_leftRows.map Grid.ofRows
private theorem box36653_8_gram221_left_eq : splitChild? row36653Orientation.signs box36653_8_gram217_right 0 0 0 8 (84480884863232) false = box36653_8_gram221_left := by decide +kernel

private def box36653_8_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram217_right 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram221_right : Option (Grid 11) := box36653_8_gram221_rightRows.map Grid.ofRows
private theorem box36653_8_gram221_right_eq : splitChild? row36653Orientation.signs box36653_8_gram217_right 0 0 0 8 (84480884863232) true = box36653_8_gram221_right := by decide +kernel

private def box36653_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram221_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_8_gram222_run0 : Option (Grid 11) := box36653_8_gram222_run0Rows.map Grid.ofRows
private theorem box36653_8_gram222_run0_eq : (box36653_8_gram221_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_8_gram222_run0 := by decide +kernel

private theorem box36653_8_gram222_run : box36653_8_gram221_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_8_gram222_run0 :=
  box36653_8_gram222_run0_eq

private def box36653_8_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram222_run0 0 0 5 8 (-109726581454584) false).map Grid.toRows)
private def box36653_8_gram222_left : Option (Grid 11) := box36653_8_gram222_leftRows.map Grid.ofRows
private theorem box36653_8_gram222_left_eq : splitChild? row36653Orientation.signs box36653_8_gram222_run0 0 0 5 8 (-109726581454584) false = box36653_8_gram222_left := by decide +kernel

private def box36653_8_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram222_run0 0 0 5 8 (-109726581454584) true).map Grid.toRows)
private def box36653_8_gram222_right : Option (Grid 11) := box36653_8_gram222_rightRows.map Grid.ofRows
private theorem box36653_8_gram222_right_eq : splitChild? row36653Orientation.signs box36653_8_gram222_run0 0 0 5 8 (-109726581454584) true = box36653_8_gram222_right := by decide +kernel

private def box36653_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram222_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285405154808250))).map Grid.toRows)
private def box36653_8_gram223_run0 : Option (Grid 11) := box36653_8_gram223_run0Rows.map Grid.ofRows
private theorem box36653_8_gram223_run0_eq : (box36653_8_gram222_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285405154808250)) = box36653_8_gram223_run0 := by decide +kernel

private def box36653_8_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram223_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram223_run8 : Option (Grid 11) := box36653_8_gram223_run8Rows.map Grid.ofRows
private theorem box36653_8_gram223_run8_eq : (box36653_8_gram223_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram223_run8 := by decide +kernel

private theorem box36653_8_gram223_run : box36653_8_gram222_left.bind (run row36653Orientation.signs 9 0xa083a340a085a0524380a285405154808250) = box36653_8_gram223_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a0524380a285405154808250 box36653_8_gram223_run0_eq (box36653_8_gram223_run8_eq)

def box36653_8_gram223 : Tree 11 := .close 9 0xa083a340a085a0524380a285405154808250
private theorem box36653_8_gram223_checked : box36653_8_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram222_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram223_run (by decide +kernel)

private def box36653_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram222_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_8_gram224_run0 : Option (Grid 11) := box36653_8_gram224_run0Rows.map Grid.ofRows
private theorem box36653_8_gram224_run0_eq : (box36653_8_gram222_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_8_gram224_run0 := by decide +kernel

private theorem box36653_8_gram224_run : box36653_8_gram222_right.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_8_gram224_run0 :=
  box36653_8_gram224_run0_eq

def box36653_8_gram224 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_8_gram224_checked : box36653_8_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram222_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram224_run (by decide +kernel)

def box36653_8_gram222 : Tree 11 := .split 3 0xa083a3844380 5 8 (-109726581454584) box36653_8_gram223 box36653_8_gram224
private theorem box36653_8_gram222_checked : box36653_8_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram221_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram222_run box36653_8_gram222_left_eq box36653_8_gram222_right_eq box36653_8_gram223_checked box36653_8_gram224_checked

private def box36653_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram221_right.bind (run row36653Orientation.signs 8 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a38461846483a643405154805380438031808150))).map Grid.toRows)
private def box36653_8_gram225_run0 : Option (Grid 11) := box36653_8_gram225_run0Rows.map Grid.ofRows
private theorem box36653_8_gram225_run0_eq : (box36653_8_gram221_right.bind (run row36653Orientation.signs 8 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a38461846483a643405154805380438031808150)) = box36653_8_gram225_run0 := by decide +kernel

private def box36653_8_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram225_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a3846184))).map Grid.toRows)
private def box36653_8_gram225_run8 : Option (Grid 11) := box36653_8_gram225_run8Rows.map Grid.ofRows
private theorem box36653_8_gram225_run8_eq : (box36653_8_gram225_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a3846184)) = box36653_8_gram225_run8 := by decide +kernel

private def box36653_8_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram225_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051643154313160652061206510618460526431))).map Grid.toRows)
private def box36653_8_gram225_run16 : Option (Grid 11) := box36653_8_gram225_run16Rows.map Grid.ofRows
private theorem box36653_8_gram225_run16_eq : (box36653_8_gram225_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051643154313160652061206510618460526431)) = box36653_8_gram225_run16 := by decide +kernel

private def box36653_8_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram225_run16.bind (run row36653Orientation.signs 6 0x408660844063605240516431))).map Grid.toRows)
private def box36653_8_gram225_run24 : Option (Grid 11) := box36653_8_gram225_run24Rows.map Grid.ofRows
private theorem box36653_8_gram225_run24_eq : (box36653_8_gram225_run16.bind (run row36653Orientation.signs 6 0x408660844063605240516431)) = box36653_8_gram225_run24 := by decide +kernel

private theorem box36653_8_gram225_run : box36653_8_gram221_right.bind (run row36653Orientation.signs 30 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a38461846483a643405154805380438031808150) = box36653_8_gram225_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a38461846483a643405154805380438031808150 box36653_8_gram225_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a3846184 box36653_8_gram225_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084406360524051643154313160652061206510618460526431 box36653_8_gram225_run16_eq (box36653_8_gram225_run24_eq)))

def box36653_8_gram225 : Tree 11 := .close 30 0x40866084406360524051643154313160652061206510618460526431438065206120605265a853a8a38461846483a643405154805380438031808150
private theorem box36653_8_gram225_checked : box36653_8_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram225_run (by decide +kernel)

def box36653_8_gram221 : Tree 11 := .split 0 0x0 0 8 (84480884863232) box36653_8_gram222 box36653_8_gram225
private theorem box36653_8_gram221_checked : box36653_8_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram217_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram221_run box36653_8_gram221_left_eq box36653_8_gram221_right_eq box36653_8_gram222_checked box36653_8_gram225_checked

def box36653_8_gram217 : Tree 11 := .split 0 0x0 5 8 (-122349429750259) box36653_8_gram218 box36653_8_gram221
private theorem box36653_8_gram217_checked : box36653_8_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram217_run box36653_8_gram217_left_eq box36653_8_gram217_right_eq box36653_8_gram218_checked box36653_8_gram221_checked

def box36653_8_gram207 : Tree 11 := .split 2 0x40512150 0 8 (71858036567557) box36653_8_gram208 box36653_8_gram217
private theorem box36653_8_gram207_checked : box36653_8_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram206_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram207_run box36653_8_gram207_left_eq box36653_8_gram207_right_eq box36653_8_gram208_checked box36653_8_gram217_checked

private theorem box36653_8_gram226_run : box36653_8_gram206_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram206_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram206_right

private def box36653_8_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram206_right 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram226_left : Option (Grid 11) := box36653_8_gram226_leftRows.map Grid.ofRows
private theorem box36653_8_gram226_left_eq : splitChild? row36653Orientation.signs box36653_8_gram206_right 0 0 0 8 (71858036567557) false = box36653_8_gram226_left := by decide +kernel

private def box36653_8_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram206_right 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram226_right : Option (Grid 11) := box36653_8_gram226_rightRows.map Grid.ofRows
private theorem box36653_8_gram226_right_eq : splitChild? row36653Orientation.signs box36653_8_gram206_right 0 0 0 8 (71858036567557) true = box36653_8_gram226_right := by decide +kernel

private theorem box36653_8_gram227_run : box36653_8_gram226_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram226_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram226_left

private def box36653_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram226_left 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram227_left : Option (Grid 11) := box36653_8_gram227_leftRows.map Grid.ofRows
private theorem box36653_8_gram227_left_eq : splitChild? row36653Orientation.signs box36653_8_gram226_left 0 0 5 8 (-122349429750259) false = box36653_8_gram227_left := by decide +kernel

private def box36653_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram226_left 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram227_right : Option (Grid 11) := box36653_8_gram227_rightRows.map Grid.ofRows
private theorem box36653_8_gram227_right_eq : splitChild? row36653Orientation.signs box36653_8_gram226_left 0 0 5 8 (-122349429750259) true = box36653_8_gram227_right := by decide +kernel

private def box36653_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram227_left.bind (run row36653Orientation.signs 3 0x605265a8a285))).map Grid.toRows)
private def box36653_8_gram228_run0 : Option (Grid 11) := box36653_8_gram228_run0Rows.map Grid.ofRows
private theorem box36653_8_gram228_run0_eq : (box36653_8_gram227_left.bind (run row36653Orientation.signs 3 0x605265a8a285)) = box36653_8_gram228_run0 := by decide +kernel

private theorem box36653_8_gram228_run : box36653_8_gram227_left.bind (run row36653Orientation.signs 3 0x605265a8a285) = box36653_8_gram228_run0 :=
  box36653_8_gram228_run0_eq

private def box36653_8_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram228_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram228_left : Option (Grid 11) := box36653_8_gram228_leftRows.map Grid.ofRows
private theorem box36653_8_gram228_left_eq : splitChild? row36653Orientation.signs box36653_8_gram228_run0 0 0 0 5 (185463671228634) false = box36653_8_gram228_left := by decide +kernel

private def box36653_8_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram228_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram228_right : Option (Grid 11) := box36653_8_gram228_rightRows.map Grid.ofRows
private theorem box36653_8_gram228_right_eq : splitChild? row36653Orientation.signs box36653_8_gram228_run0 0 0 0 5 (185463671228634) true = box36653_8_gram228_right := by decide +kernel

private def box36653_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram228_left.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a685605240515480825065208210a05260524051815021506520))).map Grid.toRows)
private def box36653_8_gram229_run0 : Option (Grid 11) := box36653_8_gram229_run0Rows.map Grid.ofRows
private theorem box36653_8_gram229_run0_eq : (box36653_8_gram228_left.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a685605240515480825065208210a05260524051815021506520)) = box36653_8_gram229_run0 := by decide +kernel

private def box36653_8_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run0.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a6856052405154808250))).map Grid.toRows)
private def box36653_8_gram229_run8 : Option (Grid 11) := box36653_8_gram229_run8Rows.map Grid.ofRows
private theorem box36653_8_gram229_run8_eq : (box36653_8_gram229_run0.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a6856052405154808250)) = box36653_8_gram229_run8 := by decide +kernel

private def box36653_8_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run8.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a08360524051))).map Grid.toRows)
private def box36653_8_gram229_run16 : Option (Grid 11) := box36653_8_gram229_run16Rows.map Grid.ofRows
private theorem box36653_8_gram229_run16_eq : (box36653_8_gram229_run8.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a08360524051)) = box36653_8_gram229_run16 := by decide +kernel

private def box36653_8_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run16.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a08360524051))).map Grid.toRows)
private def box36653_8_gram229_run24 : Option (Grid 11) := box36653_8_gram229_run24Rows.map Grid.ofRows
private theorem box36653_8_gram229_run24_eq : (box36653_8_gram229_run16.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a08360524051)) = box36653_8_gram229_run24 := by decide +kernel

private def box36653_8_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run24.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520))).map Grid.toRows)
private def box36653_8_gram229_run32 : Option (Grid 11) := box36653_8_gram229_run32Rows.map Grid.ofRows
private theorem box36653_8_gram229_run32_eq : (box36653_8_gram229_run24.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520)) = box36653_8_gram229_run32 := by decide +kernel

private def box36653_8_gram229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run32.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a386))).map Grid.toRows)
private def box36653_8_gram229_run40 : Option (Grid 11) := box36653_8_gram229_run40Rows.map Grid.ofRows
private theorem box36653_8_gram229_run40_eq : (box36653_8_gram229_run32.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a386)) = box36653_8_gram229_run40 := by decide +kernel

private def box36653_8_gram229_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run40.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286))).map Grid.toRows)
private def box36653_8_gram229_run48 : Option (Grid 11) := box36653_8_gram229_run48Rows.map Grid.ofRows
private theorem box36653_8_gram229_run48_eq : (box36653_8_gram229_run40.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286)) = box36653_8_gram229_run48 := by decide +kernel

private def box36653_8_gram229_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram229_run48.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a0))).map Grid.toRows)
private def box36653_8_gram229_run56 : Option (Grid 11) := box36653_8_gram229_run56Rows.map Grid.ofRows
private theorem box36653_8_gram229_run56_eq : (box36653_8_gram229_run48.bind (run row36653Orientation.signs 8 0x504242514051541042864086608464a0)) = box36653_8_gram229_run56 := by decide +kernel

private theorem box36653_8_gram229_run : box36653_8_gram228_left.bind (run row36653Orientation.signs 64 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a685605240515480825065208210a05260524051815021506520) = box36653_8_gram229_run56 :=
  run_from_eq row36653Orientation.signs 8 56 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a685605240515480825065208210a05260524051815021506520 box36653_8_gram229_run0_eq (run_from_eq row36653Orientation.signs 8 48 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a6856052405154808250 box36653_8_gram229_run8_eq (run_from_eq row36653Orientation.signs 8 40 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a08360524051 box36653_8_gram229_run16_eq (run_from_eq row36653Orientation.signs 8 32 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a08360524051 box36653_8_gram229_run24_eq (run_from_eq row36653Orientation.signs 8 24 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520 box36653_8_gram229_run32_eq (run_from_eq row36653Orientation.signs 8 16 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a386 box36653_8_gram229_run40_eq (run_from_eq row36653Orientation.signs 8 8 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286 box36653_8_gram229_run48_eq (box36653_8_gram229_run56_eq)))))))

def box36653_8_gram229 : Tree 11 := .close 64 0x504242514051541042864086608464a040a6a051a142428664a2421040a64286a685a154a08364a26520421040a6a3864286a685a08364a26052405154806520421040a6a3864286a685a0836052405164a054806520a386a685a0836052405154806520a386a685605240515480825065208210a05260524051815021506520
private theorem box36653_8_gram229_checked : box36653_8_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram228_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram229_run (by decide +kernel)

private def box36653_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram228_right.bind (run row36653Orientation.signs 8 0x605240515480652060524051548040515480652064a8a6854085618460524051815021506520))).map Grid.toRows)
private def box36653_8_gram230_run0 : Option (Grid 11) := box36653_8_gram230_run0Rows.map Grid.ofRows
private theorem box36653_8_gram230_run0_eq : (box36653_8_gram228_right.bind (run row36653Orientation.signs 8 0x605240515480652060524051548040515480652064a8a6854085618460524051815021506520)) = box36653_8_gram230_run0 := by decide +kernel

private def box36653_8_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram230_run0.bind (run row36653Orientation.signs 8 0x605240515480652060524051548040515480652064a8))).map Grid.toRows)
private def box36653_8_gram230_run8 : Option (Grid 11) := box36653_8_gram230_run8Rows.map Grid.ofRows
private theorem box36653_8_gram230_run8_eq : (box36653_8_gram230_run0.bind (run row36653Orientation.signs 8 0x605240515480652060524051548040515480652064a8)) = box36653_8_gram230_run8 := by decide +kernel

private def box36653_8_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram230_run8.bind (run row36653Orientation.signs 3 0x605240515480))).map Grid.toRows)
private def box36653_8_gram230_run16 : Option (Grid 11) := box36653_8_gram230_run16Rows.map Grid.ofRows
private theorem box36653_8_gram230_run16_eq : (box36653_8_gram230_run8.bind (run row36653Orientation.signs 3 0x605240515480)) = box36653_8_gram230_run16 := by decide +kernel

private theorem box36653_8_gram230_run : box36653_8_gram228_right.bind (run row36653Orientation.signs 19 0x605240515480652060524051548040515480652064a8a6854085618460524051815021506520) = box36653_8_gram230_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x605240515480652060524051548040515480652064a8a6854085618460524051815021506520 box36653_8_gram230_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x605240515480652060524051548040515480652064a8 box36653_8_gram230_run8_eq (box36653_8_gram230_run16_eq))

private def box36653_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram230_run16 0 0 0 8 (59235188271882) false).map Grid.toRows)
private def box36653_8_gram230_left : Option (Grid 11) := box36653_8_gram230_leftRows.map Grid.ofRows
private theorem box36653_8_gram230_left_eq : splitChild? row36653Orientation.signs box36653_8_gram230_run16 0 0 0 8 (59235188271882) false = box36653_8_gram230_left := by decide +kernel

private def box36653_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram230_run16 0 0 0 8 (59235188271882) true).map Grid.toRows)
private def box36653_8_gram230_right : Option (Grid 11) := box36653_8_gram230_rightRows.map Grid.ofRows
private theorem box36653_8_gram230_right_eq : splitChild? row36653Orientation.signs box36653_8_gram230_run16 0 0 0 8 (59235188271882) true = box36653_8_gram230_right := by decide +kernel

private def box36653_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram230_left.bind (run row36653Orientation.signs 8 0x50424251405150415410428640866084405164315480438031808250815061208210))).map Grid.toRows)
private def box36653_8_gram231_run0 : Option (Grid 11) := box36653_8_gram231_run0Rows.map Grid.ofRows
private theorem box36653_8_gram231_run0_eq : (box36653_8_gram230_left.bind (run row36653Orientation.signs 8 0x50424251405150415410428640866084405164315480438031808250815061208210)) = box36653_8_gram231_run0 := by decide +kernel

private def box36653_8_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram231_run0.bind (run row36653Orientation.signs 8 0x504242514051504154104286408660844051))).map Grid.toRows)
private def box36653_8_gram231_run8 : Option (Grid 11) := box36653_8_gram231_run8Rows.map Grid.ofRows
private theorem box36653_8_gram231_run8_eq : (box36653_8_gram231_run0.bind (run row36653Orientation.signs 8 0x504242514051504154104286408660844051)) = box36653_8_gram231_run8 := by decide +kernel

private def box36653_8_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram231_run8.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_8_gram231_run16 : Option (Grid 11) := box36653_8_gram231_run16Rows.map Grid.ofRows
private theorem box36653_8_gram231_run16_eq : (box36653_8_gram231_run8.bind (run row36653Orientation.signs 1 0x5042)) = box36653_8_gram231_run16 := by decide +kernel

private theorem box36653_8_gram231_run : box36653_8_gram230_left.bind (run row36653Orientation.signs 17 0x50424251405150415410428640866084405164315480438031808250815061208210) = box36653_8_gram231_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50424251405150415410428640866084405164315480438031808250815061208210 box36653_8_gram231_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504242514051504154104286408660844051 box36653_8_gram231_run8_eq (box36653_8_gram231_run16_eq))

def box36653_8_gram231 : Tree 11 := .close 17 0x50424251405150415410428640866084405164315480438031808250815061208210
private theorem box36653_8_gram231_checked : box36653_8_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram231_run (by decide +kernel)

private def box36653_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram230_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031806120))).map Grid.toRows)
private def box36653_8_gram232_run0 : Option (Grid 11) := box36653_8_gram232_run0Rows.map Grid.ofRows
private theorem box36653_8_gram232_run0_eq : (box36653_8_gram230_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031806120)) = box36653_8_gram232_run0 := by decide +kernel

private theorem box36653_8_gram232_run : box36653_8_gram230_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031806120) = box36653_8_gram232_run0 :=
  box36653_8_gram232_run0_eq

def box36653_8_gram232 : Tree 11 := .close 8 0x50414086605264316580438031806120
private theorem box36653_8_gram232_checked : box36653_8_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram230_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram232_run (by decide +kernel)

def box36653_8_gram230 : Tree 11 := .split 19 0x605240515480652060524051548040515480652064a8a6854085618460524051815021506520 0 8 (59235188271882) box36653_8_gram231 box36653_8_gram232
private theorem box36653_8_gram230_checked : box36653_8_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram228_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram230_run box36653_8_gram230_left_eq box36653_8_gram230_right_eq box36653_8_gram231_checked box36653_8_gram232_checked

def box36653_8_gram228 : Tree 11 := .split 3 0x605265a8a285 0 5 (185463671228634) box36653_8_gram229 box36653_8_gram230
private theorem box36653_8_gram228_checked : box36653_8_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram227_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram228_run box36653_8_gram228_left_eq box36653_8_gram228_right_eq box36653_8_gram229_checked box36653_8_gram230_checked

private theorem box36653_8_gram233_run : box36653_8_gram227_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram227_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram227_right

private def box36653_8_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram227_right 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram233_left : Option (Grid 11) := box36653_8_gram233_leftRows.map Grid.ofRows
private theorem box36653_8_gram233_left_eq : splitChild? row36653Orientation.signs box36653_8_gram227_right 0 0 0 5 (185463671228634) false = box36653_8_gram233_left := by decide +kernel

private def box36653_8_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram227_right 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram233_right : Option (Grid 11) := box36653_8_gram233_rightRows.map Grid.ofRows
private theorem box36653_8_gram233_right_eq : splitChild? row36653Orientation.signs box36653_8_gram227_right 0 0 0 5 (185463671228634) true = box36653_8_gram233_right := by decide +kernel

private def box36653_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram233_left.bind (run row36653Orientation.signs 8 0x4051a0525310a2853180825081502150))).map Grid.toRows)
private def box36653_8_gram234_run0 : Option (Grid 11) := box36653_8_gram234_run0Rows.map Grid.ofRows
private theorem box36653_8_gram234_run0_eq : (box36653_8_gram233_left.bind (run row36653Orientation.signs 8 0x4051a0525310a2853180825081502150)) = box36653_8_gram234_run0 := by decide +kernel

private theorem box36653_8_gram234_run : box36653_8_gram233_left.bind (run row36653Orientation.signs 8 0x4051a0525310a2853180825081502150) = box36653_8_gram234_run0 :=
  box36653_8_gram234_run0_eq

private def box36653_8_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram234_run0 0 0 5 8 (-109726581454584) false).map Grid.toRows)
private def box36653_8_gram234_left : Option (Grid 11) := box36653_8_gram234_leftRows.map Grid.ofRows
private theorem box36653_8_gram234_left_eq : splitChild? row36653Orientation.signs box36653_8_gram234_run0 0 0 5 8 (-109726581454584) false = box36653_8_gram234_left := by decide +kernel

private def box36653_8_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram234_run0 0 0 5 8 (-109726581454584) true).map Grid.toRows)
private def box36653_8_gram234_right : Option (Grid 11) := box36653_8_gram234_rightRows.map Grid.ofRows
private theorem box36653_8_gram234_right_eq : splitChild? row36653Orientation.signs box36653_8_gram234_run0 0 0 5 8 (-109726581454584) true = box36653_8_gram234_right := by decide +kernel

private def box36653_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram234_left.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685a0856582405154805380318082508150))).map Grid.toRows)
private def box36653_8_gram235_run0 : Option (Grid 11) := box36653_8_gram235_run0Rows.map Grid.ofRows
private theorem box36653_8_gram235_run0_eq : (box36653_8_gram234_left.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685a0856582405154805380318082508150)) = box36653_8_gram235_run0 := by decide +kernel

private def box36653_8_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram235_run0.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685))).map Grid.toRows)
private def box36653_8_gram235_run8 : Option (Grid 11) := box36653_8_gram235_run8Rows.map Grid.ofRows
private theorem box36653_8_gram235_run8_eq : (box36653_8_gram235_run0.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685)) = box36653_8_gram235_run8 := by decide +kernel

private def box36653_8_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram235_run8.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184))).map Grid.toRows)
private def box36653_8_gram235_run16 : Option (Grid 11) := box36653_8_gram235_run16Rows.map Grid.ofRows
private theorem box36653_8_gram235_run16_eq : (box36653_8_gram235_run8.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184)) = box36653_8_gram235_run16 := by decide +kernel

private def box36653_8_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram235_run16.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a0838162))).map Grid.toRows)
private def box36653_8_gram235_run24 : Option (Grid 11) := box36653_8_gram235_run24Rows.map Grid.ofRows
private theorem box36653_8_gram235_run24_eq : (box36653_8_gram235_run16.bind (run row36653Orientation.signs 8 0x816081306120312060a46184a0838162)) = box36653_8_gram235_run24 := by decide +kernel

private theorem box36653_8_gram235_run : box36653_8_gram234_left.bind (run row36653Orientation.signs 32 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685a0856582405154805380318082508150) = box36653_8_gram235_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685a0856582405154805380318082508150 box36653_8_gram235_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685 box36653_8_gram235_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x816081306120312060a46184a08381626032326164a032606120a36560a46184 box36653_8_gram235_run16_eq (box36653_8_gram235_run24_eq)))

def box36653_8_gram235 : Tree 11 := .close 32 0x816081306120312060a46184a08381626032326164a032606120a36560a46184a0836032405164a05480a3503210a685a0856582405154805380318082508150
private theorem box36653_8_gram235_checked : box36653_8_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram234_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram235_run (by decide +kernel)

private def box36653_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram234_right.bind (run row36653Orientation.signs 8 0x63516521632131803260815085306520612053a8a36560a46184a08364a0a386a685a08565824081538082508150))).map Grid.toRows)
private def box36653_8_gram236_run0 : Option (Grid 11) := box36653_8_gram236_run0Rows.map Grid.ofRows
private theorem box36653_8_gram236_run0_eq : (box36653_8_gram234_right.bind (run row36653Orientation.signs 8 0x63516521632131803260815085306520612053a8a36560a46184a08364a0a386a685a08565824081538082508150)) = box36653_8_gram236_run0 := by decide +kernel

private def box36653_8_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram236_run0.bind (run row36653Orientation.signs 8 0x63516521632131803260815085306520612053a8a36560a46184a08364a0))).map Grid.toRows)
private def box36653_8_gram236_run8 : Option (Grid 11) := box36653_8_gram236_run8Rows.map Grid.ofRows
private theorem box36653_8_gram236_run8_eq : (box36653_8_gram236_run0.bind (run row36653Orientation.signs 8 0x63516521632131803260815085306520612053a8a36560a46184a08364a0)) = box36653_8_gram236_run8 := by decide +kernel

private def box36653_8_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram236_run8.bind (run row36653Orientation.signs 7 0x6351652163213180326081508530))).map Grid.toRows)
private def box36653_8_gram236_run16 : Option (Grid 11) := box36653_8_gram236_run16Rows.map Grid.ofRows
private theorem box36653_8_gram236_run16_eq : (box36653_8_gram236_run8.bind (run row36653Orientation.signs 7 0x6351652163213180326081508530)) = box36653_8_gram236_run16 := by decide +kernel

private theorem box36653_8_gram236_run : box36653_8_gram234_right.bind (run row36653Orientation.signs 23 0x63516521632131803260815085306520612053a8a36560a46184a08364a0a386a685a08565824081538082508150) = box36653_8_gram236_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x63516521632131803260815085306520612053a8a36560a46184a08364a0a386a685a08565824081538082508150 box36653_8_gram236_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x63516521632131803260815085306520612053a8a36560a46184a08364a0 box36653_8_gram236_run8_eq (box36653_8_gram236_run16_eq))

def box36653_8_gram236 : Tree 11 := .close 23 0x63516521632131803260815085306520612053a8a36560a46184a08364a0a386a685a08565824081538082508150
private theorem box36653_8_gram236_checked : box36653_8_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram234_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram236_run (by decide +kernel)

def box36653_8_gram234 : Tree 11 := .split 8 0x4051a0525310a2853180825081502150 5 8 (-109726581454584) box36653_8_gram235 box36653_8_gram236
private theorem box36653_8_gram234_checked : box36653_8_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram233_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram234_run box36653_8_gram234_left_eq box36653_8_gram234_right_eq box36653_8_gram235_checked box36653_8_gram236_checked

private def box36653_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram233_right.bind (run row36653Orientation.signs 8 0x405154804051548040515480612040512150))).map Grid.toRows)
private def box36653_8_gram237_run0 : Option (Grid 11) := box36653_8_gram237_run0Rows.map Grid.ofRows
private theorem box36653_8_gram237_run0_eq : (box36653_8_gram233_right.bind (run row36653Orientation.signs 8 0x405154804051548040515480612040512150)) = box36653_8_gram237_run0 := by decide +kernel

private def box36653_8_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram237_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_8_gram237_run8 : Option (Grid 11) := box36653_8_gram237_run8Rows.map Grid.ofRows
private theorem box36653_8_gram237_run8_eq : (box36653_8_gram237_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_8_gram237_run8 := by decide +kernel

private theorem box36653_8_gram237_run : box36653_8_gram233_right.bind (run row36653Orientation.signs 9 0x405154804051548040515480612040512150) = box36653_8_gram237_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x405154804051548040515480612040512150 box36653_8_gram237_run0_eq (box36653_8_gram237_run8_eq)

private def box36653_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram237_run8 0 0 5 8 (-109726581454584) false).map Grid.toRows)
private def box36653_8_gram237_left : Option (Grid 11) := box36653_8_gram237_leftRows.map Grid.ofRows
private theorem box36653_8_gram237_left_eq : splitChild? row36653Orientation.signs box36653_8_gram237_run8 0 0 5 8 (-109726581454584) false = box36653_8_gram237_left := by decide +kernel

private def box36653_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram237_run8 0 0 5 8 (-109726581454584) true).map Grid.toRows)
private def box36653_8_gram237_right : Option (Grid 11) := box36653_8_gram237_rightRows.map Grid.ofRows
private theorem box36653_8_gram237_right_eq : splitChild? row36653Orientation.signs box36653_8_gram237_run8 0 0 5 8 (-109726581454584) true = box36653_8_gram237_right := by decide +kernel

private def box36653_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram237_left.bind (run row36653Orientation.signs 8 0x425140515480618464a8a6856520612060325310321031808150))).map Grid.toRows)
private def box36653_8_gram238_run0 : Option (Grid 11) := box36653_8_gram238_run0Rows.map Grid.ofRows
private theorem box36653_8_gram238_run0_eq : (box36653_8_gram237_left.bind (run row36653Orientation.signs 8 0x425140515480618464a8a6856520612060325310321031808150)) = box36653_8_gram238_run0 := by decide +kernel

private def box36653_8_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram238_run0.bind (run row36653Orientation.signs 5 0x425140515480618464a8))).map Grid.toRows)
private def box36653_8_gram238_run8 : Option (Grid 11) := box36653_8_gram238_run8Rows.map Grid.ofRows
private theorem box36653_8_gram238_run8_eq : (box36653_8_gram238_run0.bind (run row36653Orientation.signs 5 0x425140515480618464a8)) = box36653_8_gram238_run8 := by decide +kernel

private theorem box36653_8_gram238_run : box36653_8_gram237_left.bind (run row36653Orientation.signs 13 0x425140515480618464a8a6856520612060325310321031808150) = box36653_8_gram238_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x425140515480618464a8a6856520612060325310321031808150 box36653_8_gram238_run0_eq (box36653_8_gram238_run8_eq)

private def box36653_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram238_run8 0 0 0 8 (59235188271882) false).map Grid.toRows)
private def box36653_8_gram238_left : Option (Grid 11) := box36653_8_gram238_leftRows.map Grid.ofRows
private theorem box36653_8_gram238_left_eq : splitChild? row36653Orientation.signs box36653_8_gram238_run8 0 0 0 8 (59235188271882) false = box36653_8_gram238_left := by decide +kernel

private def box36653_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram238_run8 0 0 0 8 (59235188271882) true).map Grid.toRows)
private def box36653_8_gram238_right : Option (Grid 11) := box36653_8_gram238_rightRows.map Grid.ofRows
private theorem box36653_8_gram238_right_eq : splitChild? row36653Orientation.signs box36653_8_gram238_run8 0 0 0 8 (59235188271882) true = box36653_8_gram238_right := by decide +kernel

private def box36653_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram238_left.bind (run row36653Orientation.signs 8 0x60323261605165316184608464536153658240815480538043803280318082508150))).map Grid.toRows)
private def box36653_8_gram239_run0 : Option (Grid 11) := box36653_8_gram239_run0Rows.map Grid.ofRows
private theorem box36653_8_gram239_run0_eq : (box36653_8_gram238_left.bind (run row36653Orientation.signs 8 0x60323261605165316184608464536153658240815480538043803280318082508150)) = box36653_8_gram239_run0 := by decide +kernel

private def box36653_8_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram239_run0.bind (run row36653Orientation.signs 8 0x603232616051653161846084645361536582))).map Grid.toRows)
private def box36653_8_gram239_run8 : Option (Grid 11) := box36653_8_gram239_run8Rows.map Grid.ofRows
private theorem box36653_8_gram239_run8_eq : (box36653_8_gram239_run0.bind (run row36653Orientation.signs 8 0x603232616051653161846084645361536582)) = box36653_8_gram239_run8 := by decide +kernel

private def box36653_8_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram239_run8.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_8_gram239_run16 : Option (Grid 11) := box36653_8_gram239_run16Rows.map Grid.ofRows
private theorem box36653_8_gram239_run16_eq : (box36653_8_gram239_run8.bind (run row36653Orientation.signs 1 0x6032)) = box36653_8_gram239_run16 := by decide +kernel

private theorem box36653_8_gram239_run : box36653_8_gram238_left.bind (run row36653Orientation.signs 17 0x60323261605165316184608464536153658240815480538043803280318082508150) = box36653_8_gram239_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60323261605165316184608464536153658240815480538043803280318082508150 box36653_8_gram239_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x603232616051653161846084645361536582 box36653_8_gram239_run8_eq (box36653_8_gram239_run16_eq))

def box36653_8_gram239 : Tree 11 := .close 17 0x60323261605165316184608464536153658240815480538043803280318082508150
private theorem box36653_8_gram239_checked : box36653_8_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram238_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram239_run (by decide +kernel)

private def box36653_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram238_right.bind (run row36653Orientation.signs 8 0x108440638162615260524052405165315431432153104286618465823261643153804380318082508150))).map Grid.toRows)
private def box36653_8_gram240_run0 : Option (Grid 11) := box36653_8_gram240_run0Rows.map Grid.ofRows
private theorem box36653_8_gram240_run0_eq : (box36653_8_gram238_right.bind (run row36653Orientation.signs 8 0x108440638162615260524052405165315431432153104286618465823261643153804380318082508150)) = box36653_8_gram240_run0 := by decide +kernel

private def box36653_8_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram240_run0.bind (run row36653Orientation.signs 8 0x1084406381626152605240524051653154314321531042866184))).map Grid.toRows)
private def box36653_8_gram240_run8 : Option (Grid 11) := box36653_8_gram240_run8Rows.map Grid.ofRows
private theorem box36653_8_gram240_run8_eq : (box36653_8_gram240_run0.bind (run row36653Orientation.signs 8 0x1084406381626152605240524051653154314321531042866184)) = box36653_8_gram240_run8 := by decide +kernel

private def box36653_8_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram240_run8.bind (run row36653Orientation.signs 5 0x10844063816261526052))).map Grid.toRows)
private def box36653_8_gram240_run16 : Option (Grid 11) := box36653_8_gram240_run16Rows.map Grid.ofRows
private theorem box36653_8_gram240_run16_eq : (box36653_8_gram240_run8.bind (run row36653Orientation.signs 5 0x10844063816261526052)) = box36653_8_gram240_run16 := by decide +kernel

private theorem box36653_8_gram240_run : box36653_8_gram238_right.bind (run row36653Orientation.signs 21 0x108440638162615260524052405165315431432153104286618465823261643153804380318082508150) = box36653_8_gram240_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x108440638162615260524052405165315431432153104286618465823261643153804380318082508150 box36653_8_gram240_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x1084406381626152605240524051653154314321531042866184 box36653_8_gram240_run8_eq (box36653_8_gram240_run16_eq))

def box36653_8_gram240 : Tree 11 := .close 21 0x108440638162615260524052405165315431432153104286618465823261643153804380318082508150
private theorem box36653_8_gram240_checked : box36653_8_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram238_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram240_run (by decide +kernel)

def box36653_8_gram238 : Tree 11 := .split 13 0x425140515480618464a8a6856520612060325310321031808150 0 8 (59235188271882) box36653_8_gram239 box36653_8_gram240
private theorem box36653_8_gram238_checked : box36653_8_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram237_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram238_run box36653_8_gram238_left_eq box36653_8_gram238_right_eq box36653_8_gram239_checked box36653_8_gram240_checked

private def box36653_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram237_right.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052a685a285658240515480318082508150))).map Grid.toRows)
private def box36653_8_gram241_run0 : Option (Grid 11) := box36653_8_gram241_run0Rows.map Grid.ofRows
private theorem box36653_8_gram241_run0_eq : (box36653_8_gram237_right.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052a685a285658240515480318082508150)) = box36653_8_gram241_run0 := by decide +kernel

private def box36653_8_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram241_run0.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052))).map Grid.toRows)
private def box36653_8_gram241_run8 : Option (Grid 11) := box36653_8_gram241_run8Rows.map Grid.ofRows
private theorem box36653_8_gram241_run8_eq : (box36653_8_gram241_run0.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052)) = box36653_8_gram241_run8 := by decide +kernel

private def box36653_8_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram241_run8.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a03260))).map Grid.toRows)
private def box36653_8_gram241_run16 : Option (Grid 11) := box36653_8_gram241_run16Rows.map Grid.ofRows
private theorem box36653_8_gram241_run16_eq : (box36653_8_gram241_run8.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a03260)) = box36653_8_gram241_run16 := by decide +kernel

private def box36653_8_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram241_run16.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a680))).map Grid.toRows)
private def box36653_8_gram241_run24 : Option (Grid 11) := box36653_8_gram241_run24Rows.map Grid.ofRows
private theorem box36653_8_gram241_run24_eq : (box36653_8_gram241_run16.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120312060a4618481626032326164a0a680)) = box36653_8_gram241_run24 := by decide +kernel

private def box36653_8_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram241_run24.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120))).map Grid.toRows)
private def box36653_8_gram241_run32 : Option (Grid 11) := box36653_8_gram241_run32Rows.map Grid.ofRows
private theorem box36653_8_gram241_run32_eq : (box36653_8_gram241_run24.bind (run row36653Orientation.signs 8 0x63216180318032608160316081306120)) = box36653_8_gram241_run32 := by decide +kernel

private theorem box36653_8_gram241_run : box36653_8_gram237_right.bind (run row36653Orientation.signs 40 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052a685a285658240515480318082508150) = box36653_8_gram241_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052a685a285658240515480318082508150 box36653_8_gram241_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052 box36653_8_gram241_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a03260 box36653_8_gram241_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x63216180318032608160316081306120312060a4618481626032326164a0a680 box36653_8_gram241_run24_eq (box36653_8_gram241_run32_eq))))

def box36653_8_gram241 : Tree 11 := .close 40 0x63216180318032608160316081306120312060a4618481626032326164a0a68032606120312061846032326164a032606120312060323261618464a0a085a052a685a285658240515480318082508150
private theorem box36653_8_gram241_checked : box36653_8_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram237_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram241_run (by decide +kernel)

def box36653_8_gram237 : Tree 11 := .split 9 0x405154804051548040515480612040512150 5 8 (-109726581454584) box36653_8_gram238 box36653_8_gram241
private theorem box36653_8_gram237_checked : box36653_8_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram233_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram237_run box36653_8_gram237_left_eq box36653_8_gram237_right_eq box36653_8_gram238_checked box36653_8_gram241_checked

def box36653_8_gram233 : Tree 11 := .split 0 0x0 0 5 (185463671228634) box36653_8_gram234 box36653_8_gram237
private theorem box36653_8_gram233_checked : box36653_8_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram227_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram233_run box36653_8_gram233_left_eq box36653_8_gram233_right_eq box36653_8_gram234_checked box36653_8_gram237_checked

def box36653_8_gram227 : Tree 11 := .split 0 0x0 5 8 (-122349429750259) box36653_8_gram228 box36653_8_gram233
private theorem box36653_8_gram227_checked : box36653_8_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram226_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram227_run box36653_8_gram227_left_eq box36653_8_gram227_right_eq box36653_8_gram228_checked box36653_8_gram233_checked

private def box36653_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram226_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_8_gram242_run0 : Option (Grid 11) := box36653_8_gram242_run0Rows.map Grid.ofRows
private theorem box36653_8_gram242_run0_eq : (box36653_8_gram226_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_8_gram242_run0 := by decide +kernel

private theorem box36653_8_gram242_run : box36653_8_gram226_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_8_gram242_run0 :=
  box36653_8_gram242_run0_eq

private def box36653_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram242_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram242_left : Option (Grid 11) := box36653_8_gram242_leftRows.map Grid.ofRows
private theorem box36653_8_gram242_left_eq : splitChild? row36653Orientation.signs box36653_8_gram242_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram242_left := by decide +kernel

private def box36653_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram242_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram242_right : Option (Grid 11) := box36653_8_gram242_rightRows.map Grid.ofRows
private theorem box36653_8_gram242_right_eq : splitChild? row36653Orientation.signs box36653_8_gram242_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram242_right := by decide +kernel

private def box36653_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram242_left.bind (run row36653Orientation.signs 8 0x5041408640636052643065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_8_gram243_run0 : Option (Grid 11) := box36653_8_gram243_run0Rows.map Grid.ofRows
private theorem box36653_8_gram243_run0_eq : (box36653_8_gram242_left.bind (run row36653Orientation.signs 8 0x5041408640636052643065a8a64360524380652040856052405165805480)) = box36653_8_gram243_run0 := by decide +kernel

private def box36653_8_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram243_run0.bind (run row36653Orientation.signs 7 0x5041408640636052643065a8a643))).map Grid.toRows)
private def box36653_8_gram243_run8 : Option (Grid 11) := box36653_8_gram243_run8Rows.map Grid.ofRows
private theorem box36653_8_gram243_run8_eq : (box36653_8_gram243_run0.bind (run row36653Orientation.signs 7 0x5041408640636052643065a8a643)) = box36653_8_gram243_run8 := by decide +kernel

private theorem box36653_8_gram243_run : box36653_8_gram242_left.bind (run row36653Orientation.signs 15 0x5041408640636052643065a8a64360524380652040856052405165805480) = box36653_8_gram243_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5041408640636052643065a8a64360524380652040856052405165805480 box36653_8_gram243_run0_eq (box36653_8_gram243_run8_eq)

def box36653_8_gram243 : Tree 11 := .close 15 0x5041408640636052643065a8a64360524380652040856052405165805480
private theorem box36653_8_gram243_checked : box36653_8_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram242_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram243_run (by decide +kernel)

private theorem box36653_8_gram244_run : box36653_8_gram242_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram242_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram242_right

private def box36653_8_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram242_right 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram244_left : Option (Grid 11) := box36653_8_gram244_leftRows.map Grid.ofRows
private theorem box36653_8_gram244_left_eq : splitChild? row36653Orientation.signs box36653_8_gram242_right 0 0 0 5 (185463671228634) false = box36653_8_gram244_left := by decide +kernel

private def box36653_8_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram242_right 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram244_right : Option (Grid 11) := box36653_8_gram244_rightRows.map Grid.ofRows
private theorem box36653_8_gram244_right_eq : splitChild? row36653Orientation.signs box36653_8_gram242_right 0 0 0 5 (185463671228634) true = box36653_8_gram244_right := by decide +kernel

private def box36653_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram244_left.bind (run row36653Orientation.signs 8 0x40515480326061206032405154803210425140515480318081502150))).map Grid.toRows)
private def box36653_8_gram245_run0 : Option (Grid 11) := box36653_8_gram245_run0Rows.map Grid.ofRows
private theorem box36653_8_gram245_run0_eq : (box36653_8_gram244_left.bind (run row36653Orientation.signs 8 0x40515480326061206032405154803210425140515480318081502150)) = box36653_8_gram245_run0 := by decide +kernel

private def box36653_8_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram245_run0.bind (run row36653Orientation.signs 6 0x405154803260612060324051))).map Grid.toRows)
private def box36653_8_gram245_run8 : Option (Grid 11) := box36653_8_gram245_run8Rows.map Grid.ofRows
private theorem box36653_8_gram245_run8_eq : (box36653_8_gram245_run0.bind (run row36653Orientation.signs 6 0x405154803260612060324051)) = box36653_8_gram245_run8 := by decide +kernel

private theorem box36653_8_gram245_run : box36653_8_gram244_left.bind (run row36653Orientation.signs 14 0x40515480326061206032405154803210425140515480318081502150) = box36653_8_gram245_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40515480326061206032405154803210425140515480318081502150 box36653_8_gram245_run0_eq (box36653_8_gram245_run8_eq)

private def box36653_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram245_run8 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram245_left : Option (Grid 11) := box36653_8_gram245_leftRows.map Grid.ofRows
private theorem box36653_8_gram245_left_eq : splitChild? row36653Orientation.signs box36653_8_gram245_run8 0 0 0 8 (84480884863232) false = box36653_8_gram245_left := by decide +kernel

private def box36653_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram245_run8 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram245_right : Option (Grid 11) := box36653_8_gram245_rightRows.map Grid.ofRows
private theorem box36653_8_gram245_right_eq : splitChild? row36653Orientation.signs box36653_8_gram245_run8 0 0 0 8 (84480884863232) true = box36653_8_gram245_right := by decide +kernel

private def box36653_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram245_left.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a28561846483405154804380318082508150))).map Grid.toRows)
private def box36653_8_gram246_run0 : Option (Grid 11) := box36653_8_gram246_run0Rows.map Grid.ofRows
private theorem box36653_8_gram246_run0_eq : (box36653_8_gram245_left.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a28561846483405154804380318082508150)) = box36653_8_gram246_run0 := by decide +kernel

private def box36653_8_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram246_run0.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a285))).map Grid.toRows)
private def box36653_8_gram246_run8 : Option (Grid 11) := box36653_8_gram246_run8Rows.map Grid.ofRows
private theorem box36653_8_gram246_run8_eq : (box36653_8_gram246_run0.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a285)) = box36653_8_gram246_run8 := by decide +kernel

private def box36653_8_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram246_run8.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a1424051824165316431543142314321652061204286))).map Grid.toRows)
private def box36653_8_gram246_run16 : Option (Grid 11) := box36653_8_gram246_run16Rows.map Grid.ofRows
private theorem box36653_8_gram246_run16_eq : (box36653_8_gram246_run8.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a1424051824165316431543142314321652061204286)) = box36653_8_gram246_run16 := by decide +kernel

private def box36653_8_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram246_run16.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a14240518241))).map Grid.toRows)
private def box36653_8_gram246_run24 : Option (Grid 11) := box36653_8_gram246_run24Rows.map Grid.ofRows
private theorem box36653_8_gram246_run24_eq : (box36653_8_gram246_run16.bind (run row36653Orientation.signs 8 0x8410408681a560844063816260524052a14240518241)) = box36653_8_gram246_run24 := by decide +kernel

private def box36653_8_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram246_run24.bind (run row36653Orientation.signs 3 0x8410408681a5))).map Grid.toRows)
private def box36653_8_gram246_run32 : Option (Grid 11) := box36653_8_gram246_run32Rows.map Grid.ofRows
private theorem box36653_8_gram246_run32_eq : (box36653_8_gram246_run24.bind (run row36653Orientation.signs 3 0x8410408681a5)) = box36653_8_gram246_run32 := by decide +kernel

private theorem box36653_8_gram246_run : box36653_8_gram245_left.bind (run row36653Orientation.signs 35 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a28561846483405154804380318082508150) = box36653_8_gram246_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a28561846483405154804380318082508150 box36653_8_gram246_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a285 box36653_8_gram246_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x8410408681a560844063816260524052a1424051824165316431543142314321652061204286 box36653_8_gram246_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x8410408681a560844063816260524052a14240518241 box36653_8_gram246_run24_eq (box36653_8_gram246_run32_eq))))

def box36653_8_gram246 : Tree 11 := .close 35 0x8410408681a560844063816260524052a14240518241653164315431423143216520612042866184603232616431538043805310a28561846483405154804380318082508150
private theorem box36653_8_gram246_checked : box36653_8_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram245_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram246_run (by decide +kernel)

private def box36653_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram245_right.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051643154315380438065205320612065a86184a64360524051658054804380318082508150))).map Grid.toRows)
private def box36653_8_gram247_run0 : Option (Grid 11) := box36653_8_gram247_run0Rows.map Grid.ofRows
private theorem box36653_8_gram247_run0_eq : (box36653_8_gram245_right.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051643154315380438065205320612065a86184a64360524051658054804380318082508150)) = box36653_8_gram247_run0 := by decide +kernel

private def box36653_8_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram247_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051643154315380438065205320612065a86184a643))).map Grid.toRows)
private def box36653_8_gram247_run8 : Option (Grid 11) := box36653_8_gram247_run8Rows.map Grid.ofRows
private theorem box36653_8_gram247_run8_eq : (box36653_8_gram247_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051643154315380438065205320612065a86184a643)) = box36653_8_gram247_run8 := by decide +kernel

private def box36653_8_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram247_run8.bind (run row36653Orientation.signs 8 0x5420541042104286408640636052405164315431))).map Grid.toRows)
private def box36653_8_gram247_run16 : Option (Grid 11) := box36653_8_gram247_run16Rows.map Grid.ofRows
private theorem box36653_8_gram247_run16_eq : (box36653_8_gram247_run8.bind (run row36653Orientation.signs 8 0x5420541042104286408640636052405164315431)) = box36653_8_gram247_run16 := by decide +kernel

private def box36653_8_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram247_run16.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_8_gram247_run24 : Option (Grid 11) := box36653_8_gram247_run24Rows.map Grid.ofRows
private theorem box36653_8_gram247_run24_eq : (box36653_8_gram247_run16.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_8_gram247_run24 := by decide +kernel

private theorem box36653_8_gram247_run : box36653_8_gram245_right.bind (run row36653Orientation.signs 26 0x54205410421042864086406360524051643154315380438065205320612065a86184a64360524051658054804380318082508150) = box36653_8_gram247_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x54205410421042864086406360524051643154315380438065205320612065a86184a64360524051658054804380318082508150 box36653_8_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x54205410421042864086406360524051643154315380438065205320612065a86184a643 box36653_8_gram247_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042104286408640636052405164315431 box36653_8_gram247_run16_eq (box36653_8_gram247_run24_eq)))

def box36653_8_gram247 : Tree 11 := .close 26 0x54205410421042864086406360524051643154315380438065205320612065a86184a64360524051658054804380318082508150
private theorem box36653_8_gram247_checked : box36653_8_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram245_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram247_run (by decide +kernel)

def box36653_8_gram245 : Tree 11 := .split 14 0x40515480326061206032405154803210425140515480318081502150 0 8 (84480884863232) box36653_8_gram246 box36653_8_gram247
private theorem box36653_8_gram245_checked : box36653_8_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram244_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram245_run box36653_8_gram245_left_eq box36653_8_gram245_right_eq box36653_8_gram246_checked box36653_8_gram247_checked

private def box36653_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram244_right.bind (run row36653Orientation.signs 8 0x5320421032106052405165805480318081502150))).map Grid.toRows)
private def box36653_8_gram248_run0 : Option (Grid 11) := box36653_8_gram248_run0Rows.map Grid.ofRows
private theorem box36653_8_gram248_run0_eq : (box36653_8_gram244_right.bind (run row36653Orientation.signs 8 0x5320421032106052405165805480318081502150)) = box36653_8_gram248_run0 := by decide +kernel

private def box36653_8_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram248_run0.bind (run row36653Orientation.signs 2 0x53204210))).map Grid.toRows)
private def box36653_8_gram248_run8 : Option (Grid 11) := box36653_8_gram248_run8Rows.map Grid.ofRows
private theorem box36653_8_gram248_run8_eq : (box36653_8_gram248_run0.bind (run row36653Orientation.signs 2 0x53204210)) = box36653_8_gram248_run8 := by decide +kernel

private theorem box36653_8_gram248_run : box36653_8_gram244_right.bind (run row36653Orientation.signs 10 0x5320421032106052405165805480318081502150) = box36653_8_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5320421032106052405165805480318081502150 box36653_8_gram248_run0_eq (box36653_8_gram248_run8_eq)

private def box36653_8_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram248_run8 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram248_left : Option (Grid 11) := box36653_8_gram248_leftRows.map Grid.ofRows
private theorem box36653_8_gram248_left_eq : splitChild? row36653Orientation.signs box36653_8_gram248_run8 0 0 0 8 (84480884863232) false = box36653_8_gram248_left := by decide +kernel

private def box36653_8_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram248_run8 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram248_right : Option (Grid 11) := box36653_8_gram248_rightRows.map Grid.ofRows
private theorem box36653_8_gram248_right_eq : splitChild? row36653Orientation.signs box36653_8_gram248_run8 0 0 0 8 (84480884863232) true = box36653_8_gram248_right := by decide +kernel

private def box36653_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram248_left.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a35460523261405165316431548043806520532061203210618464536052405154316580538043803180825081506520))).map Grid.toRows)
private def box36653_8_gram249_run0 : Option (Grid 11) := box36653_8_gram249_run0Rows.map Grid.ofRows
private theorem box36653_8_gram249_run0_eq : (box36653_8_gram248_left.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a35460523261405165316431548043806520532061203210618464536052405154316580538043803180825081506520)) = box36653_8_gram249_run0 := by decide +kernel

private def box36653_8_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram249_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a354605232614051653164315480438065205320612032106184645360524051))).map Grid.toRows)
private def box36653_8_gram249_run8 : Option (Grid 11) := box36653_8_gram249_run8Rows.map Grid.ofRows
private theorem box36653_8_gram249_run8_eq : (box36653_8_gram249_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a354605232614051653164315480438065205320612032106184645360524051)) = box36653_8_gram249_run8 := by decide +kernel

private def box36653_8_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram249_run8.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a3546052326140516531643154804380))).map Grid.toRows)
private def box36653_8_gram249_run16 : Option (Grid 11) := box36653_8_gram249_run16Rows.map Grid.ofRows
private theorem box36653_8_gram249_run16_eq : (box36653_8_gram249_run8.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a3546052326140516531643154804380)) = box36653_8_gram249_run16 := by decide +kernel

private def box36653_8_gram249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram249_run16.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184))).map Grid.toRows)
private def box36653_8_gram249_run24 : Option (Grid 11) := box36653_8_gram249_run24Rows.map Grid.ofRows
private theorem box36653_8_gram249_run24_eq : (box36653_8_gram249_run16.bind (run row36653Orientation.signs 8 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184)) = box36653_8_gram249_run24 := by decide +kernel

private def box36653_8_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram249_run24.bind (run row36653Orientation.signs 8 0x408660844063645360524052405165315431423143215380))).map Grid.toRows)
private def box36653_8_gram249_run32 : Option (Grid 11) := box36653_8_gram249_run32Rows.map Grid.ofRows
private theorem box36653_8_gram249_run32_eq : (box36653_8_gram249_run24.bind (run row36653Orientation.signs 8 0x408660844063645360524052405165315431423143215380)) = box36653_8_gram249_run32 := by decide +kernel

private def box36653_8_gram249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram249_run32.bind (run row36653Orientation.signs 4 0x4086608440636453))).map Grid.toRows)
private def box36653_8_gram249_run40 : Option (Grid 11) := box36653_8_gram249_run40Rows.map Grid.ofRows
private theorem box36653_8_gram249_run40_eq : (box36653_8_gram249_run32.bind (run row36653Orientation.signs 4 0x4086608440636453)) = box36653_8_gram249_run40 := by decide +kernel

private theorem box36653_8_gram249_run : box36653_8_gram248_left.bind (run row36653Orientation.signs 44 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a35460523261405165316431548043806520532061203210618464536052405154316580538043803180825081506520) = box36653_8_gram249_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a35460523261405165316431548043806520532061203210618464536052405154316580538043803180825081506520 box36653_8_gram249_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a354605232614051653164315480438065205320612032106184645360524051 box36653_8_gram249_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a3546052326140516531643154804380 box36653_8_gram249_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184 box36653_8_gram249_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x408660844063645360524052405165315431423143215380 box36653_8_gram249_run32_eq (box36653_8_gram249_run40_eq)))))

def box36653_8_gram249 : Tree 11 := .close 44 0x4086608440636453605240524051653154314231432153804380326065205320612053a842866184a35460523261405165316431548043806520532061203210618464536052405154316580538043803180825081506520
private theorem box36653_8_gram249_checked : box36653_8_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram249_run (by decide +kernel)

private def box36653_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram248_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150))).map Grid.toRows)
private def box36653_8_gram250_run0 : Option (Grid 11) := box36653_8_gram250_run0Rows.map Grid.ofRows
private theorem box36653_8_gram250_run0_eq : (box36653_8_gram248_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150)) = box36653_8_gram250_run0 := by decide +kernel

private def box36653_8_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram250_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a643))).map Grid.toRows)
private def box36653_8_gram250_run8 : Option (Grid 11) := box36653_8_gram250_run8Rows.map Grid.ofRows
private theorem box36653_8_gram250_run8_eq : (box36653_8_gram250_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321065a8a643)) = box36653_8_gram250_run8 := by decide +kernel

private def box36653_8_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram250_run8.bind (run row36653Orientation.signs 5 0x40866084406364536052))).map Grid.toRows)
private def box36653_8_gram250_run16 : Option (Grid 11) := box36653_8_gram250_run16Rows.map Grid.ofRows
private theorem box36653_8_gram250_run16_eq : (box36653_8_gram250_run8.bind (run row36653Orientation.signs 5 0x40866084406364536052)) = box36653_8_gram250_run16 := by decide +kernel

private theorem box36653_8_gram250_run : box36653_8_gram248_right.bind (run row36653Orientation.signs 21 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150) = box36653_8_gram250_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150 box36653_8_gram250_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4086608440636453605240515431438065205320321065a8a643 box36653_8_gram250_run8_eq (box36653_8_gram250_run16_eq))

def box36653_8_gram250 : Tree 11 := .close 21 0x4086608440636453605240515431438065205320321065a8a64360524051543165805380438031808150
private theorem box36653_8_gram250_checked : box36653_8_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram250_run (by decide +kernel)

def box36653_8_gram248 : Tree 11 := .split 10 0x5320421032106052405165805480318081502150 0 8 (84480884863232) box36653_8_gram249 box36653_8_gram250
private theorem box36653_8_gram248_checked : box36653_8_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram248_run box36653_8_gram248_left_eq box36653_8_gram248_right_eq box36653_8_gram249_checked box36653_8_gram250_checked

def box36653_8_gram244 : Tree 11 := .split 0 0x0 0 5 (185463671228634) box36653_8_gram245 box36653_8_gram248
private theorem box36653_8_gram244_checked : box36653_8_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram242_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram244_run box36653_8_gram244_left_eq box36653_8_gram244_right_eq box36653_8_gram245_checked box36653_8_gram248_checked

def box36653_8_gram242 : Tree 11 := .split 1 0x4051 5 8 (-122349429750259) box36653_8_gram243 box36653_8_gram244
private theorem box36653_8_gram242_checked : box36653_8_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram226_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram242_run box36653_8_gram242_left_eq box36653_8_gram242_right_eq box36653_8_gram243_checked box36653_8_gram244_checked

def box36653_8_gram226 : Tree 11 := .split 0 0x0 0 8 (71858036567557) box36653_8_gram227 box36653_8_gram242
private theorem box36653_8_gram226_checked : box36653_8_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram206_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram226_run box36653_8_gram226_left_eq box36653_8_gram226_right_eq box36653_8_gram227_checked box36653_8_gram242_checked

def box36653_8_gram206 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram207 box36653_8_gram226
private theorem box36653_8_gram206_checked : box36653_8_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram200_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram206_run box36653_8_gram206_left_eq box36653_8_gram206_right_eq box36653_8_gram207_checked box36653_8_gram226_checked

def box36653_8_gram200 : Tree 11 := .split 1 0xa083 5 8 (-147595126341609) box36653_8_gram201 box36653_8_gram206
theorem box36653_8_gram200_checked : box36653_8_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram200_run box36653_8_gram200_left_eq box36653_8_gram200_right_eq box36653_8_gram201_checked box36653_8_gram206_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
