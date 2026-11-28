module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram206_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram207_run0 : Option (Grid 11) := box36653_10_gram207_run0Rows.map Grid.ofRows
private theorem box36653_10_gram207_run0_eq : (box36653_10_gram206_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram207_run0 := by decide +kernel

private theorem box36653_10_gram207_run : box36653_10_gram206_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram207_run0 :=
  box36653_10_gram207_run0_eq

private def box36653_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram207_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram207_left : Option (Grid 11) := box36653_10_gram207_leftRows.map Grid.ofRows
private theorem box36653_10_gram207_left_eq : splitChild? row36653Orientation.signs box36653_10_gram207_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram207_left := by decide +kernel

private def box36653_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram207_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram207_right : Option (Grid 11) := box36653_10_gram207_rightRows.map Grid.ofRows
private theorem box36653_10_gram207_right_eq : splitChild? row36653Orientation.signs box36653_10_gram207_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram207_right := by decide +kernel

private def box36653_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram207_left.bind (run row36653Orientation.signs 8 0x60526520605265206052652060526520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_10_gram208_run0 : Option (Grid 11) := box36653_10_gram208_run0Rows.map Grid.ofRows
private theorem box36653_10_gram208_run0_eq : (box36653_10_gram207_left.bind (run row36653Orientation.signs 8 0x60526520605265206052652060526520a2856052405165a854a882a5)) = box36653_10_gram208_run0 := by decide +kernel

private def box36653_10_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram208_run0.bind (run row36653Orientation.signs 6 0x605265206052652060526520))).map Grid.toRows)
private def box36653_10_gram208_run8 : Option (Grid 11) := box36653_10_gram208_run8Rows.map Grid.ofRows
private theorem box36653_10_gram208_run8_eq : (box36653_10_gram208_run0.bind (run row36653Orientation.signs 6 0x605265206052652060526520)) = box36653_10_gram208_run8 := by decide +kernel

private theorem box36653_10_gram208_run : box36653_10_gram207_left.bind (run row36653Orientation.signs 14 0x60526520605265206052652060526520a2856052405165a854a882a5) = box36653_10_gram208_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x60526520605265206052652060526520a2856052405165a854a882a5 box36653_10_gram208_run0_eq (box36653_10_gram208_run8_eq)

private def box36653_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram208_run8 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram208_left : Option (Grid 11) := box36653_10_gram208_leftRows.map Grid.ofRows
private theorem box36653_10_gram208_left_eq : splitChild? row36653Orientation.signs box36653_10_gram208_run8 0 0 0 5 (173895602054986) false = box36653_10_gram208_left := by decide +kernel

private def box36653_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram208_run8 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram208_right : Option (Grid 11) := box36653_10_gram208_rightRows.map Grid.ofRows
private theorem box36653_10_gram208_right_eq : splitChild? row36653Orientation.signs box36653_10_gram208_run8 0 0 0 5 (173895602054986) true = box36653_10_gram208_right := by decide +kernel

private def box36653_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram208_left.bind (run row36653Orientation.signs 8 0x806464806450652040868063605264a06520a685a0526052))).map Grid.toRows)
private def box36653_10_gram209_run0 : Option (Grid 11) := box36653_10_gram209_run0Rows.map Grid.ofRows
private theorem box36653_10_gram209_run0_eq : (box36653_10_gram208_left.bind (run row36653Orientation.signs 8 0x806464806450652040868063605264a06520a685a0526052)) = box36653_10_gram209_run0 := by decide +kernel

private def box36653_10_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram209_run0.bind (run row36653Orientation.signs 4 0x8064648064506520))).map Grid.toRows)
private def box36653_10_gram209_run8 : Option (Grid 11) := box36653_10_gram209_run8Rows.map Grid.ofRows
private theorem box36653_10_gram209_run8_eq : (box36653_10_gram209_run0.bind (run row36653Orientation.signs 4 0x8064648064506520)) = box36653_10_gram209_run8 := by decide +kernel

private theorem box36653_10_gram209_run : box36653_10_gram208_left.bind (run row36653Orientation.signs 12 0x806464806450652040868063605264a06520a685a0526052) = box36653_10_gram209_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x806464806450652040868063605264a06520a685a0526052 box36653_10_gram209_run0_eq (box36653_10_gram209_run8_eq)

def box36653_10_gram209 : Tree 11 := .close 12 0x806464806450652040868063605264a06520a685a0526052
private theorem box36653_10_gram209_checked : box36653_10_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram209_run (by decide +kernel)

private def box36653_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram208_right.bind (run row36653Orientation.signs 8 0x8064405164806450541040866052652064a8a68560526520))).map Grid.toRows)
private def box36653_10_gram210_run0 : Option (Grid 11) := box36653_10_gram210_run0Rows.map Grid.ofRows
private theorem box36653_10_gram210_run0_eq : (box36653_10_gram208_right.bind (run row36653Orientation.signs 8 0x8064405164806450541040866052652064a8a68560526520)) = box36653_10_gram210_run0 := by decide +kernel

private def box36653_10_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram210_run0.bind (run row36653Orientation.signs 4 0x8064405164806450))).map Grid.toRows)
private def box36653_10_gram210_run8 : Option (Grid 11) := box36653_10_gram210_run8Rows.map Grid.ofRows
private theorem box36653_10_gram210_run8_eq : (box36653_10_gram210_run0.bind (run row36653Orientation.signs 4 0x8064405164806450)) = box36653_10_gram210_run8 := by decide +kernel

private theorem box36653_10_gram210_run : box36653_10_gram208_right.bind (run row36653Orientation.signs 12 0x8064405164806450541040866052652064a8a68560526520) = box36653_10_gram210_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8064405164806450541040866052652064a8a68560526520 box36653_10_gram210_run0_eq (box36653_10_gram210_run8_eq)

def box36653_10_gram210 : Tree 11 := .close 12 0x8064405164806450541040866052652064a8a68560526520
private theorem box36653_10_gram210_checked : box36653_10_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram210_run (by decide +kernel)

def box36653_10_gram208 : Tree 11 := .split 14 0x60526520605265206052652060526520a2856052405165a854a882a5 0 5 (173895602054986) box36653_10_gram209 box36653_10_gram210
private theorem box36653_10_gram208_checked : box36653_10_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram208_run box36653_10_gram208_left_eq box36653_10_gram208_right_eq box36653_10_gram209_checked box36653_10_gram210_checked

private theorem box36653_10_gram211_run : box36653_10_gram207_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram207_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram207_right

private def box36653_10_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram207_right 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram211_left : Option (Grid 11) := box36653_10_gram211_leftRows.map Grid.ofRows
private theorem box36653_10_gram211_left_eq : splitChild? row36653Orientation.signs box36653_10_gram207_right 0 0 0 5 (173895602054986) false = box36653_10_gram211_left := by decide +kernel

private def box36653_10_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram207_right 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram211_right : Option (Grid 11) := box36653_10_gram211_rightRows.map Grid.ofRows
private theorem box36653_10_gram211_right_eq : splitChild? row36653Orientation.signs box36653_10_gram207_right 0 0 0 5 (173895602054986) true = box36653_10_gram211_right := by decide +kernel

private def box36653_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram211_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram212_run0 : Option (Grid 11) := box36653_10_gram212_run0Rows.map Grid.ofRows
private theorem box36653_10_gram212_run0_eq : (box36653_10_gram211_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram212_run0 := by decide +kernel

private theorem box36653_10_gram212_run : box36653_10_gram211_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram212_run0 :=
  box36653_10_gram212_run0_eq

private def box36653_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram212_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram212_left : Option (Grid 11) := box36653_10_gram212_leftRows.map Grid.ofRows
private theorem box36653_10_gram212_left_eq : splitChild? row36653Orientation.signs box36653_10_gram212_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram212_left := by decide +kernel

private def box36653_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram212_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram212_right : Option (Grid 11) := box36653_10_gram212_rightRows.map Grid.ofRows
private theorem box36653_10_gram212_right_eq : splitChild? row36653Orientation.signs box36653_10_gram212_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram212_right := by decide +kernel

private def box36653_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram212_left.bind (run row36653Orientation.signs 8 0xa68560526520a0526052405165a854a8a285))).map Grid.toRows)
private def box36653_10_gram213_run0 : Option (Grid 11) := box36653_10_gram213_run0Rows.map Grid.ofRows
private theorem box36653_10_gram213_run0_eq : (box36653_10_gram212_left.bind (run row36653Orientation.signs 8 0xa68560526520a0526052405165a854a8a285)) = box36653_10_gram213_run0 := by decide +kernel

private def box36653_10_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram213_run0.bind (run row36653Orientation.signs 1 0xa685))).map Grid.toRows)
private def box36653_10_gram213_run8 : Option (Grid 11) := box36653_10_gram213_run8Rows.map Grid.ofRows
private theorem box36653_10_gram213_run8_eq : (box36653_10_gram213_run0.bind (run row36653Orientation.signs 1 0xa685)) = box36653_10_gram213_run8 := by decide +kernel

private theorem box36653_10_gram213_run : box36653_10_gram212_left.bind (run row36653Orientation.signs 9 0xa68560526520a0526052405165a854a8a285) = box36653_10_gram213_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa68560526520a0526052405165a854a8a285 box36653_10_gram213_run0_eq (box36653_10_gram213_run8_eq)

private def box36653_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram213_run8 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram213_left : Option (Grid 11) := box36653_10_gram213_leftRows.map Grid.ofRows
private theorem box36653_10_gram213_left_eq : splitChild? row36653Orientation.signs box36653_10_gram213_run8 0 0 0 8 (23591716447107) false = box36653_10_gram213_left := by decide +kernel

private def box36653_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram213_run8 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram213_right : Option (Grid 11) := box36653_10_gram213_rightRows.map Grid.ofRows
private theorem box36653_10_gram213_right_eq : splitChild? row36653Orientation.signs box36653_10_gram213_run8 0 0 0 8 (23591716447107) true = box36653_10_gram213_right := by decide +kernel

private def box36653_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram213_left.bind (run row36653Orientation.signs 8 0x106565a4618481646052a680648065206120541064a84086a685a0656184a0836083658264a0a68082508150))).map Grid.toRows)
private def box36653_10_gram214_run0 : Option (Grid 11) := box36653_10_gram214_run0Rows.map Grid.ofRows
private theorem box36653_10_gram214_run0_eq : (box36653_10_gram213_left.bind (run row36653Orientation.signs 8 0x106565a4618481646052a680648065206120541064a84086a685a0656184a0836083658264a0a68082508150)) = box36653_10_gram214_run0 := by decide +kernel

private def box36653_10_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram214_run0.bind (run row36653Orientation.signs 8 0x106565a4618481646052a680648065206120541064a84086a685a065))).map Grid.toRows)
private def box36653_10_gram214_run8 : Option (Grid 11) := box36653_10_gram214_run8Rows.map Grid.ofRows
private theorem box36653_10_gram214_run8_eq : (box36653_10_gram214_run0.bind (run row36653Orientation.signs 8 0x106565a4618481646052a680648065206120541064a84086a685a065)) = box36653_10_gram214_run8 := by decide +kernel

private def box36653_10_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram214_run8.bind (run row36653Orientation.signs 6 0x106565a4618481646052a680))).map Grid.toRows)
private def box36653_10_gram214_run16 : Option (Grid 11) := box36653_10_gram214_run16Rows.map Grid.ofRows
private theorem box36653_10_gram214_run16_eq : (box36653_10_gram214_run8.bind (run row36653Orientation.signs 6 0x106565a4618481646052a680)) = box36653_10_gram214_run16 := by decide +kernel

private theorem box36653_10_gram214_run : box36653_10_gram213_left.bind (run row36653Orientation.signs 22 0x106565a4618481646052a680648065206120541064a84086a685a0656184a0836083658264a0a68082508150) = box36653_10_gram214_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x106565a4618481646052a680648065206120541064a84086a685a0656184a0836083658264a0a68082508150 box36653_10_gram214_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x106565a4618481646052a680648065206120541064a84086a685a065 box36653_10_gram214_run8_eq (box36653_10_gram214_run16_eq))

def box36653_10_gram214 : Tree 11 := .close 22 0x106565a4618481646052a680648065206120541064a84086a685a0656184a0836083658264a0a68082508150
private theorem box36653_10_gram214_checked : box36653_10_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram213_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram214_run (by decide +kernel)

private def box36653_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram213_right.bind (run row36653Orientation.signs 6 0x64a06120a685a08365828250))).map Grid.toRows)
private def box36653_10_gram215_run0 : Option (Grid 11) := box36653_10_gram215_run0Rows.map Grid.ofRows
private theorem box36653_10_gram215_run0_eq : (box36653_10_gram213_right.bind (run row36653Orientation.signs 6 0x64a06120a685a08365828250)) = box36653_10_gram215_run0 := by decide +kernel

private theorem box36653_10_gram215_run : box36653_10_gram213_right.bind (run row36653Orientation.signs 6 0x64a06120a685a08365828250) = box36653_10_gram215_run0 :=
  box36653_10_gram215_run0_eq

private def box36653_10_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram215_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram215_left : Option (Grid 11) := box36653_10_gram215_leftRows.map Grid.ofRows
private theorem box36653_10_gram215_left_eq : splitChild? row36653Orientation.signs box36653_10_gram215_run0 0 0 0 5 (161370278254329) false = box36653_10_gram215_left := by decide +kernel

private def box36653_10_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram215_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram215_right : Option (Grid 11) := box36653_10_gram215_rightRows.map Grid.ofRows
private theorem box36653_10_gram215_right_eq : splitChild? row36653Orientation.signs box36653_10_gram215_run0 0 0 0 5 (161370278254329) true = box36653_10_gram215_right := by decide +kernel

private def box36653_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram215_left.bind (run row36653Orientation.signs 8 0x6032326160516321658031603210618465826052613232803180825081502150))).map Grid.toRows)
private def box36653_10_gram216_run0 : Option (Grid 11) := box36653_10_gram216_run0Rows.map Grid.ofRows
private theorem box36653_10_gram216_run0_eq : (box36653_10_gram215_left.bind (run row36653Orientation.signs 8 0x6032326160516321658031603210618465826052613232803180825081502150)) = box36653_10_gram216_run0 := by decide +kernel

private def box36653_10_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram216_run0.bind (run row36653Orientation.signs 8 0x60323261605163216580316032106184))).map Grid.toRows)
private def box36653_10_gram216_run8 : Option (Grid 11) := box36653_10_gram216_run8Rows.map Grid.ofRows
private theorem box36653_10_gram216_run8_eq : (box36653_10_gram216_run0.bind (run row36653Orientation.signs 8 0x60323261605163216580316032106184)) = box36653_10_gram216_run8 := by decide +kernel

private theorem box36653_10_gram216_run : box36653_10_gram215_left.bind (run row36653Orientation.signs 16 0x6032326160516321658031603210618465826052613232803180825081502150) = box36653_10_gram216_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6032326160516321658031603210618465826052613232803180825081502150 box36653_10_gram216_run0_eq (box36653_10_gram216_run8_eq)

def box36653_10_gram216 : Tree 11 := .close 16 0x6032326160516321658031603210618465826052613232803180825081502150
private theorem box36653_10_gram216_checked : box36653_10_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram215_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram216_run (by decide +kernel)

private def box36653_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram215_right.bind (run row36653Orientation.signs 8 0x108381623162613232613160612032106184318081502150))).map Grid.toRows)
private def box36653_10_gram217_run0 : Option (Grid 11) := box36653_10_gram217_run0Rows.map Grid.ofRows
private theorem box36653_10_gram217_run0_eq : (box36653_10_gram215_right.bind (run row36653Orientation.signs 8 0x108381623162613232613160612032106184318081502150)) = box36653_10_gram217_run0 := by decide +kernel

private def box36653_10_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram217_run0.bind (run row36653Orientation.signs 4 0x1083816231626132))).map Grid.toRows)
private def box36653_10_gram217_run8 : Option (Grid 11) := box36653_10_gram217_run8Rows.map Grid.ofRows
private theorem box36653_10_gram217_run8_eq : (box36653_10_gram217_run0.bind (run row36653Orientation.signs 4 0x1083816231626132)) = box36653_10_gram217_run8 := by decide +kernel

private theorem box36653_10_gram217_run : box36653_10_gram215_right.bind (run row36653Orientation.signs 12 0x108381623162613232613160612032106184318081502150) = box36653_10_gram217_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x108381623162613232613160612032106184318081502150 box36653_10_gram217_run0_eq (box36653_10_gram217_run8_eq)

def box36653_10_gram217 : Tree 11 := .close 12 0x108381623162613232613160612032106184318081502150
private theorem box36653_10_gram217_checked : box36653_10_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram215_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram217_run (by decide +kernel)

def box36653_10_gram215 : Tree 11 := .split 6 0x64a06120a685a08365828250 0 5 (161370278254329) box36653_10_gram216 box36653_10_gram217
private theorem box36653_10_gram215_checked : box36653_10_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram213_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram215_run box36653_10_gram215_left_eq box36653_10_gram215_right_eq box36653_10_gram216_checked box36653_10_gram217_checked

def box36653_10_gram213 : Tree 11 := .split 9 0xa68560526520a0526052405165a854a8a285 0 8 (23591716447107) box36653_10_gram214 box36653_10_gram215
private theorem box36653_10_gram213_checked : box36653_10_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram212_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram213_run box36653_10_gram213_left_eq box36653_10_gram213_right_eq box36653_10_gram214_checked box36653_10_gram215_checked

private def box36653_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram212_right.bind (run row36653Orientation.signs 8 0xa085a0525310a685a2856582318082508150))).map Grid.toRows)
private def box36653_10_gram218_run0 : Option (Grid 11) := box36653_10_gram218_run0Rows.map Grid.ofRows
private theorem box36653_10_gram218_run0_eq : (box36653_10_gram212_right.bind (run row36653Orientation.signs 8 0xa085a0525310a685a2856582318082508150)) = box36653_10_gram218_run0 := by decide +kernel

private def box36653_10_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram218_run0.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_10_gram218_run8 : Option (Grid 11) := box36653_10_gram218_run8Rows.map Grid.ofRows
private theorem box36653_10_gram218_run8_eq : (box36653_10_gram218_run0.bind (run row36653Orientation.signs 1 0xa085)) = box36653_10_gram218_run8 := by decide +kernel

private theorem box36653_10_gram218_run : box36653_10_gram212_right.bind (run row36653Orientation.signs 9 0xa085a0525310a685a2856582318082508150) = box36653_10_gram218_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa085a0525310a685a2856582318082508150 box36653_10_gram218_run0_eq (box36653_10_gram218_run8_eq)

private def box36653_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram218_run8 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram218_left : Option (Grid 11) := box36653_10_gram218_leftRows.map Grid.ofRows
private theorem box36653_10_gram218_left_eq : splitChild? row36653Orientation.signs box36653_10_gram218_run8 0 0 0 8 (23591716447107) false = box36653_10_gram218_left := by decide +kernel

private def box36653_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram218_run8 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram218_right : Option (Grid 11) := box36653_10_gram218_rightRows.map Grid.ofRows
private theorem box36653_10_gram218_right_eq : splitChild? row36653Orientation.signs box36653_10_gram218_run8 0 0 0 8 (23591716447107) true = box36653_10_gram218_right := by decide +kernel

private def box36653_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram218_left.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a0836083658260526532a68053803280318082508150))).map Grid.toRows)
private def box36653_10_gram219_run0 : Option (Grid 11) := box36653_10_gram219_run0Rows.map Grid.ofRows
private theorem box36653_10_gram219_run0_eq : (box36653_10_gram218_left.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a0836083658260526532a68053803280318082508150)) = box36653_10_gram219_run0 := by decide +kernel

private def box36653_10_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram219_run0.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a08360836582))).map Grid.toRows)
private def box36653_10_gram219_run8 : Option (Grid 11) := box36653_10_gram219_run8Rows.map Grid.ofRows
private theorem box36653_10_gram219_run8_eq : (box36653_10_gram219_run0.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a08360836582)) = box36653_10_gram219_run8 := by decide +kernel

private def box36653_10_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram219_run8.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a180325061205310))).map Grid.toRows)
private def box36653_10_gram219_run16 : Option (Grid 11) := box36653_10_gram219_run16Rows.map Grid.ofRows
private theorem box36653_10_gram219_run16_eq : (box36653_10_gram219_run8.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a180325061205310)) = box36653_10_gram219_run16 := by decide +kernel

private def box36653_10_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram219_run16.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a16531656184))).map Grid.toRows)
private def box36653_10_gram219_run24 : Option (Grid 11) := box36653_10_gram219_run24Rows.map Grid.ofRows
private theorem box36653_10_gram219_run24_eq : (box36653_10_gram219_run16.bind (run row36653Orientation.signs 8 0x406260526042653264a142a1425160514051321054a642a621a64286a685a16531656184)) = box36653_10_gram219_run24 := by decide +kernel

private def box36653_10_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram219_run24.bind (run row36653Orientation.signs 8 0x406260526042653264a142a14251605140513210))).map Grid.toRows)
private def box36653_10_gram219_run32 : Option (Grid 11) := box36653_10_gram219_run32Rows.map Grid.ofRows
private theorem box36653_10_gram219_run32_eq : (box36653_10_gram219_run24.bind (run row36653Orientation.signs 8 0x406260526042653264a142a14251605140513210)) = box36653_10_gram219_run32 := by decide +kernel

private def box36653_10_gram219_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram219_run32.bind (run row36653Orientation.signs 2 0x40626052))).map Grid.toRows)
private def box36653_10_gram219_run40 : Option (Grid 11) := box36653_10_gram219_run40Rows.map Grid.ofRows
private theorem box36653_10_gram219_run40_eq : (box36653_10_gram219_run32.bind (run row36653Orientation.signs 2 0x40626052)) = box36653_10_gram219_run40 := by decide +kernel

private theorem box36653_10_gram219_run : box36653_10_gram218_left.bind (run row36653Orientation.signs 42 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a0836083658260526532a68053803280318082508150) = box36653_10_gram219_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a0836083658260526532a68053803280318082508150 box36653_10_gram219_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a08360836582 box36653_10_gram219_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a180325061205310 box36653_10_gram219_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x406260526042653264a142a1425160514051321054a642a621a64286a685a16531656184 box36653_10_gram219_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x406260526042653264a142a14251605140513210 box36653_10_gram219_run32_eq (box36653_10_gram219_run40_eq)))))

def box36653_10_gram219 : Tree 11 := .close 42 0x406260526042653264a142a1425160514051321054a642a621a64286a685a165316561846532613254a1a680a18032506120531064a853a8a285a085a365a0836083658260526532a68053803280318082508150
private theorem box36653_10_gram219_checked : box36653_10_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram218_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram219_run (by decide +kernel)

private def box36653_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram218_right.bind (run row36653Orientation.signs 8 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a68053103210a085a0836582318082508150))).map Grid.toRows)
private def box36653_10_gram220_run0 : Option (Grid 11) := box36653_10_gram220_run0Rows.map Grid.ofRows
private theorem box36653_10_gram220_run0_eq : (box36653_10_gram218_right.bind (run row36653Orientation.signs 8 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a68053103210a085a0836582318082508150)) = box36653_10_gram220_run0 := by decide +kernel

private def box36653_10_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram220_run0.bind (run row36653Orientation.signs 8 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a680))).map Grid.toRows)
private def box36653_10_gram220_run8 : Option (Grid 11) := box36653_10_gram220_run8Rows.map Grid.ofRows
private theorem box36653_10_gram220_run8_eq : (box36653_10_gram220_run0.bind (run row36653Orientation.signs 8 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a680)) = box36653_10_gram220_run8 := by decide +kernel

private def box36653_10_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram220_run8.bind (run row36653Orientation.signs 8 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a680))).map Grid.toRows)
private def box36653_10_gram220_run16 : Option (Grid 11) := box36653_10_gram220_run16Rows.map Grid.ofRows
private theorem box36653_10_gram220_run16_eq : (box36653_10_gram220_run8.bind (run row36653Orientation.signs 8 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a680)) = box36653_10_gram220_run16 := by decide +kernel

private def box36653_10_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram220_run16.bind (run row36653Orientation.signs 6 0x53a8a365a08365324051a680))).map Grid.toRows)
private def box36653_10_gram220_run24 : Option (Grid 11) := box36653_10_gram220_run24Rows.map Grid.ofRows
private theorem box36653_10_gram220_run24_eq : (box36653_10_gram220_run16.bind (run row36653Orientation.signs 6 0x53a8a365a08365324051a680)) = box36653_10_gram220_run24 := by decide +kernel

private theorem box36653_10_gram220_run : box36653_10_gram218_right.bind (run row36653Orientation.signs 30 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a68053103210a085a0836582318082508150) = box36653_10_gram220_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a68053103210a085a0836582318082508150 box36653_10_gram220_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a680 box36653_10_gram220_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a680 box36653_10_gram220_run16_eq (box36653_10_gram220_run24_eq)))

private def box36653_10_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram220_run24 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram220_left : Option (Grid 11) := box36653_10_gram220_leftRows.map Grid.ofRows
private theorem box36653_10_gram220_left_eq : splitChild? row36653Orientation.signs box36653_10_gram220_run24 0 0 5 8 (-111268983051704) false = box36653_10_gram220_left := by decide +kernel

private def box36653_10_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram220_run24 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram220_right : Option (Grid 11) := box36653_10_gram220_rightRows.map Grid.ofRows
private theorem box36653_10_gram220_right_eq : splitChild? row36653Orientation.signs box36653_10_gram220_run24 0 0 5 8 (-111268983051704) true = box36653_10_gram220_right := by decide +kernel

private def box36653_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram220_left.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a08560a46184a083653264a0825081504210))).map Grid.toRows)
private def box36653_10_gram221_run0 : Option (Grid 11) := box36653_10_gram221_run0Rows.map Grid.ofRows
private theorem box36653_10_gram221_run0_eq : (box36653_10_gram220_left.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a08560a46184a083653264a0825081504210)) = box36653_10_gram221_run0 := by decide +kernel

private def box36653_10_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram221_run0.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a085))).map Grid.toRows)
private def box36653_10_gram221_run8 : Option (Grid 11) := box36653_10_gram221_run8Rows.map Grid.ofRows
private theorem box36653_10_gram221_run8_eq : (box36653_10_gram221_run0.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a085)) = box36653_10_gram221_run8 := by decide +kernel

private def box36653_10_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram221_run8.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150))).map Grid.toRows)
private def box36653_10_gram221_run16 : Option (Grid 11) := box36653_10_gram221_run16Rows.map Grid.ofRows
private theorem box36653_10_gram221_run16_eq : (box36653_10_gram221_run8.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150)) = box36653_10_gram221_run16 := by decide +kernel

private def box36653_10_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram221_run16.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a083))).map Grid.toRows)
private def box36653_10_gram221_run24 : Option (Grid 11) := box36653_10_gram221_run24Rows.map Grid.ofRows
private theorem box36653_10_gram221_run24_eq : (box36653_10_gram221_run16.bind (run row36653Orientation.signs 8 0x6321316032502150612053a850a8a3856184a083)) = box36653_10_gram221_run24 := by decide +kernel

private def box36653_10_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram221_run24.bind (run row36653Orientation.signs 2 0x63213160))).map Grid.toRows)
private def box36653_10_gram221_run32 : Option (Grid 11) := box36653_10_gram221_run32Rows.map Grid.ofRows
private theorem box36653_10_gram221_run32_eq : (box36653_10_gram221_run24.bind (run row36653Orientation.signs 2 0x63213160)) = box36653_10_gram221_run32 := by decide +kernel

private theorem box36653_10_gram221_run : box36653_10_gram220_left.bind (run row36653Orientation.signs 34 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a08560a46184a083653264a0825081504210) = box36653_10_gram221_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a08560a46184a083653264a0825081504210 box36653_10_gram221_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a085 box36653_10_gram221_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150 box36653_10_gram221_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6321316032502150612053a850a8a3856184a083 box36653_10_gram221_run24_eq (box36653_10_gram221_run32_eq))))

def box36653_10_gram221 : Tree 11 := .close 34 0x6321316032502150612053a850a8a3856184a08364a260a2605142a03180a36081502150612050a842a640a64286a685a285a08560a46184a083653264a0825081504210
private theorem box36653_10_gram221_checked : box36653_10_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram220_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram221_run (by decide +kernel)

private def box36653_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram220_right.bind (run row36653Orientation.signs 8 0xa41040a6a685a16561846532a6803250612053a8a085a36560a464a05380))).map Grid.toRows)
private def box36653_10_gram222_run0 : Option (Grid 11) := box36653_10_gram222_run0Rows.map Grid.ofRows
private theorem box36653_10_gram222_run0_eq : (box36653_10_gram220_right.bind (run row36653Orientation.signs 8 0xa41040a6a685a16561846532a6803250612053a8a085a36560a464a05380)) = box36653_10_gram222_run0 := by decide +kernel

private def box36653_10_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram222_run0.bind (run row36653Orientation.signs 7 0xa41040a6a685a16561846532a680))).map Grid.toRows)
private def box36653_10_gram222_run8 : Option (Grid 11) := box36653_10_gram222_run8Rows.map Grid.ofRows
private theorem box36653_10_gram222_run8_eq : (box36653_10_gram222_run0.bind (run row36653Orientation.signs 7 0xa41040a6a685a16561846532a680)) = box36653_10_gram222_run8 := by decide +kernel

private theorem box36653_10_gram222_run : box36653_10_gram220_right.bind (run row36653Orientation.signs 15 0xa41040a6a685a16561846532a6803250612053a8a085a36560a464a05380) = box36653_10_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa41040a6a685a16561846532a6803250612053a8a085a36560a464a05380 box36653_10_gram222_run0_eq (box36653_10_gram222_run8_eq)

def box36653_10_gram222 : Tree 11 := .close 15 0xa41040a6a685a16561846532a6803250612053a8a085a36560a464a05380
private theorem box36653_10_gram222_checked : box36653_10_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram220_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram222_run (by decide +kernel)

def box36653_10_gram220 : Tree 11 := .split 30 0x53a8a365a08365324051a68053a8a3656052653253a8a3656532a68053a8a365a0836052653253a8a365a68053103210a085a0836582318082508150 5 8 (-111268983051704) box36653_10_gram221 box36653_10_gram222
private theorem box36653_10_gram220_checked : box36653_10_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram218_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram220_run box36653_10_gram220_left_eq box36653_10_gram220_right_eq box36653_10_gram221_checked box36653_10_gram222_checked

def box36653_10_gram218 : Tree 11 := .split 9 0xa085a0525310a685a2856582318082508150 0 8 (23591716447107) box36653_10_gram219 box36653_10_gram220
private theorem box36653_10_gram218_checked : box36653_10_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram218_run box36653_10_gram218_left_eq box36653_10_gram218_right_eq box36653_10_gram219_checked box36653_10_gram220_checked

def box36653_10_gram212 : Tree 11 := .split 1 0x2150 5 8 (-123794306852361) box36653_10_gram213 box36653_10_gram218
private theorem box36653_10_gram212_checked : box36653_10_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram211_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram212_run box36653_10_gram212_left_eq box36653_10_gram212_right_eq box36653_10_gram213_checked box36653_10_gram218_checked

private theorem box36653_10_gram223_run : box36653_10_gram211_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram211_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram211_right

private def box36653_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram211_right 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram223_left : Option (Grid 11) := box36653_10_gram223_leftRows.map Grid.ofRows
private theorem box36653_10_gram223_left_eq : splitChild? row36653Orientation.signs box36653_10_gram211_right 0 0 5 8 (-123794306852361) false = box36653_10_gram223_left := by decide +kernel

private def box36653_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram211_right 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram223_right : Option (Grid 11) := box36653_10_gram223_rightRows.map Grid.ofRows
private theorem box36653_10_gram223_right_eq : splitChild? row36653Orientation.signs box36653_10_gram211_right 0 0 5 8 (-123794306852361) true = box36653_10_gram223_right := by decide +kernel

private def box36653_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram223_left.bind (run row36653Orientation.signs 4 0x6052405165a8a285))).map Grid.toRows)
private def box36653_10_gram224_run0 : Option (Grid 11) := box36653_10_gram224_run0Rows.map Grid.ofRows
private theorem box36653_10_gram224_run0_eq : (box36653_10_gram223_left.bind (run row36653Orientation.signs 4 0x6052405165a8a285)) = box36653_10_gram224_run0 := by decide +kernel

private theorem box36653_10_gram224_run : box36653_10_gram223_left.bind (run row36653Orientation.signs 4 0x6052405165a8a285) = box36653_10_gram224_run0 :=
  box36653_10_gram224_run0_eq

private def box36653_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram224_run0 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram224_left : Option (Grid 11) := box36653_10_gram224_leftRows.map Grid.ofRows
private theorem box36653_10_gram224_left_eq : splitChild? row36653Orientation.signs box36653_10_gram224_run0 0 0 0 8 (23591716447107) false = box36653_10_gram224_left := by decide +kernel

private def box36653_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram224_run0 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram224_right : Option (Grid 11) := box36653_10_gram224_rightRows.map Grid.ofRows
private theorem box36653_10_gram224_right_eq : splitChild? row36653Orientation.signs box36653_10_gram224_run0 0 0 0 8 (23591716447107) true = box36653_10_gram224_right := by decide +kernel

private def box36653_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram224_left.bind (run row36653Orientation.signs 8 0x541054a640a6a685a065506260526520a685608360526520))).map Grid.toRows)
private def box36653_10_gram225_run0 : Option (Grid 11) := box36653_10_gram225_run0Rows.map Grid.ofRows
private theorem box36653_10_gram225_run0_eq : (box36653_10_gram224_left.bind (run row36653Orientation.signs 8 0x541054a640a6a685a065506260526520a685608360526520)) = box36653_10_gram225_run0 := by decide +kernel

private def box36653_10_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram225_run0.bind (run row36653Orientation.signs 4 0x541054a640a6a685))).map Grid.toRows)
private def box36653_10_gram225_run8 : Option (Grid 11) := box36653_10_gram225_run8Rows.map Grid.ofRows
private theorem box36653_10_gram225_run8_eq : (box36653_10_gram225_run0.bind (run row36653Orientation.signs 4 0x541054a640a6a685)) = box36653_10_gram225_run8 := by decide +kernel

private theorem box36653_10_gram225_run : box36653_10_gram224_left.bind (run row36653Orientation.signs 12 0x541054a640a6a685a065506260526520a685608360526520) = box36653_10_gram225_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x541054a640a6a685a065506260526520a685608360526520 box36653_10_gram225_run0_eq (box36653_10_gram225_run8_eq)

def box36653_10_gram225 : Tree 11 := .close 12 0x541054a640a6a685a065506260526520a685608360526520
private theorem box36653_10_gram225_checked : box36653_10_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram224_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram225_run (by decide +kernel)

private def box36653_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram224_right.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_10_gram226_run0 : Option (Grid 11) := box36653_10_gram226_run0Rows.map Grid.ofRows
private theorem box36653_10_gram226_run0_eq : (box36653_10_gram224_right.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_10_gram226_run0 := by decide +kernel

private theorem box36653_10_gram226_run : box36653_10_gram224_right.bind (run row36653Orientation.signs 2 0x60526520) = box36653_10_gram226_run0 :=
  box36653_10_gram226_run0_eq

private def box36653_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram226_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram226_left : Option (Grid 11) := box36653_10_gram226_leftRows.map Grid.ofRows
private theorem box36653_10_gram226_left_eq : splitChild? row36653Orientation.signs box36653_10_gram226_run0 0 0 0 5 (186420925855643) false = box36653_10_gram226_left := by decide +kernel

private def box36653_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram226_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram226_right : Option (Grid 11) := box36653_10_gram226_rightRows.map Grid.ofRows
private theorem box36653_10_gram226_right_eq : splitChild? row36653Orientation.signs box36653_10_gram226_run0 0 0 0 5 (186420925855643) true = box36653_10_gram226_right := by decide +kernel

private def box36653_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram226_left.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a685618460526520321064a8a685605231808250815021506520))).map Grid.toRows)
private def box36653_10_gram227_run0 : Option (Grid 11) := box36653_10_gram227_run0Rows.map Grid.ofRows
private theorem box36653_10_gram227_run0_eq : (box36653_10_gram226_left.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a685618460526520321064a8a685605231808250815021506520)) = box36653_10_gram227_run0 := by decide +kernel

private def box36653_10_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run0.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a6856184605265203210))).map Grid.toRows)
private def box36653_10_gram227_run8 : Option (Grid 11) := box36653_10_gram227_run8Rows.map Grid.ofRows
private theorem box36653_10_gram227_run8_eq : (box36653_10_gram227_run0.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a6856184605265203210)) = box36653_10_gram227_run8 := by decide +kernel

private def box36653_10_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run8.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a6856184605261323160))).map Grid.toRows)
private def box36653_10_gram227_run16 : Option (Grid 11) := box36653_10_gram227_run16Rows.map Grid.ofRows
private theorem box36653_10_gram227_run16_eq : (box36653_10_gram227_run8.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a6856184605261323160)) = box36653_10_gram227_run16 := by decide +kernel

private def box36653_10_gram227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run16.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a6856184405154806180))).map Grid.toRows)
private def box36653_10_gram227_run24 : Option (Grid 11) := box36653_10_gram227_run24Rows.map Grid.ofRows
private theorem box36653_10_gram227_run24_eq : (box36653_10_gram227_run16.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a6856184405154806180)) = box36653_10_gram227_run24 := by decide +kernel

private def box36653_10_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run24.bind (run row36653Orientation.signs 8 0x6321632061203120321021866184826360526132608132616431438081303120651061846132326140516431548043808130312061846132))).map Grid.toRows)
private def box36653_10_gram227_run32 : Option (Grid 11) := box36653_10_gram227_run32Rows.map Grid.ofRows
private theorem box36653_10_gram227_run32_eq : (box36653_10_gram227_run24.bind (run row36653Orientation.signs 8 0x6321632061203120321021866184826360526132608132616431438081303120651061846132326140516431548043808130312061846132)) = box36653_10_gram227_run32 := by decide +kernel

private def box36653_10_gram227_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run32.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261))).map Grid.toRows)
private def box36653_10_gram227_run40 : Option (Grid 11) := box36653_10_gram227_run40Rows.map Grid.ofRows
private theorem box36653_10_gram227_run40_eq : (box36653_10_gram227_run32.bind (run row36653Orientation.signs 8 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261)) = box36653_10_gram227_run40 := by decide +kernel

private def box36653_10_gram227_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run40.bind (run row36653Orientation.signs 8 0x632163206120312032102186618482636052613260813261))).map Grid.toRows)
private def box36653_10_gram227_run48 : Option (Grid 11) := box36653_10_gram227_run48Rows.map Grid.ofRows
private theorem box36653_10_gram227_run48_eq : (box36653_10_gram227_run40.bind (run row36653Orientation.signs 8 0x632163206120312032102186618482636052613260813261)) = box36653_10_gram227_run48 := by decide +kernel

private def box36653_10_gram227_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram227_run48.bind (run row36653Orientation.signs 4 0x6321632061203120))).map Grid.toRows)
private def box36653_10_gram227_run56 : Option (Grid 11) := box36653_10_gram227_run56Rows.map Grid.ofRows
private theorem box36653_10_gram227_run56_eq : (box36653_10_gram227_run48.bind (run row36653Orientation.signs 4 0x6321632061203120)) = box36653_10_gram227_run56 := by decide +kernel

private theorem box36653_10_gram227_run : box36653_10_gram226_left.bind (run row36653Orientation.signs 60 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a685618460526520321064a8a685605231808250815021506520) = box36653_10_gram227_run56 :=
  run_from_eq row36653Orientation.signs 8 52 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a685618460526520321064a8a685605231808250815021506520 box36653_10_gram227_run0_eq (run_from_eq row36653Orientation.signs 8 44 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a6856184605265203210 box36653_10_gram227_run8_eq (run_from_eq row36653Orientation.signs 8 36 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a6856184605261323160 box36653_10_gram227_run16_eq (run_from_eq row36653Orientation.signs 8 28 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a6856184405154806180 box36653_10_gram227_run24_eq (run_from_eq row36653Orientation.signs 8 20 0x6321632061203120321021866184826360526132608132616431438081303120651061846132326140516431548043808130312061846132 box36653_10_gram227_run32_eq (run_from_eq row36653Orientation.signs 8 12 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261 box36653_10_gram227_run40_eq (run_from_eq row36653Orientation.signs 8 4 0x632163206120312032102186618482636052613260813261 box36653_10_gram227_run48_eq (box36653_10_gram227_run56_eq)))))))

def box36653_10_gram227 : Tree 11 := .close 60 0x63216320612031203210218661848263605261326081326164314380813031206510618461323261405164315480438081303120618461323261321064a8a68561844051548061803160652064a8a68561846052613231606520612064a8a685618460526520321064a8a685605231808250815021506520
private theorem box36653_10_gram227_checked : box36653_10_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram227_run (by decide +kernel)

private def box36653_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram226_right.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a6856052405154808250652082106052815021506520))).map Grid.toRows)
private def box36653_10_gram228_run0 : Option (Grid 11) := box36653_10_gram228_run0Rows.map Grid.ofRows
private theorem box36653_10_gram228_run0_eq : (box36653_10_gram226_right.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a6856052405154808250652082106052815021506520)) = box36653_10_gram228_run0 := by decide +kernel

private def box36653_10_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram228_run0.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a68560524051))).map Grid.toRows)
private def box36653_10_gram228_run8 : Option (Grid 11) := box36653_10_gram228_run8Rows.map Grid.ofRows
private theorem box36653_10_gram228_run8_eq : (box36653_10_gram228_run0.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a68560524051)) = box36653_10_gram228_run8 := by decide +kernel

private def box36653_10_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram228_run8.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685))).map Grid.toRows)
private def box36653_10_gram228_run16 : Option (Grid 11) := box36653_10_gram228_run16Rows.map Grid.ofRows
private theorem box36653_10_gram228_run16_eq : (box36653_10_gram228_run8.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685)) = box36653_10_gram228_run16 := by decide +kernel

private def box36653_10_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram228_run16.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a685))).map Grid.toRows)
private def box36653_10_gram228_run24 : Option (Grid 11) := box36653_10_gram228_run24Rows.map Grid.ofRows
private theorem box36653_10_gram228_run24_eq : (box36653_10_gram228_run16.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a685)) = box36653_10_gram228_run24 := by decide +kernel

private def box36653_10_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram228_run24.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286))).map Grid.toRows)
private def box36653_10_gram228_run32 : Option (Grid 11) := box36653_10_gram228_run32Rows.map Grid.ofRows
private theorem box36653_10_gram228_run32_eq : (box36653_10_gram228_run24.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286)) = box36653_10_gram228_run32 := by decide +kernel

private def box36653_10_gram228_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram228_run32.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083))).map Grid.toRows)
private def box36653_10_gram228_run40 : Option (Grid 11) := box36653_10_gram228_run40Rows.map Grid.ofRows
private theorem box36653_10_gram228_run40_eq : (box36653_10_gram228_run32.bind (run row36653Orientation.signs 8 0x542054104286408664a2425140515410408664a040a6a051a083)) = box36653_10_gram228_run40 := by decide +kernel

private def box36653_10_gram228_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram228_run40.bind (run row36653Orientation.signs 5 0x542054104286408664a2))).map Grid.toRows)
private def box36653_10_gram228_run48 : Option (Grid 11) := box36653_10_gram228_run48Rows.map Grid.ofRows
private theorem box36653_10_gram228_run48_eq : (box36653_10_gram228_run40.bind (run row36653Orientation.signs 5 0x542054104286408664a2)) = box36653_10_gram228_run48 := by decide +kernel

private theorem box36653_10_gram228_run : box36653_10_gram226_right.bind (run row36653Orientation.signs 53 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a6856052405154808250652082106052815021506520) = box36653_10_gram228_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a6856052405154808250652082106052815021506520 box36653_10_gram228_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a68560524051 box36653_10_gram228_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685 box36653_10_gram228_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a685 box36653_10_gram228_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286 box36653_10_gram228_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x542054104286408664a2425140515410408664a040a6a051a083 box36653_10_gram228_run40_eq (box36653_10_gram228_run48_eq))))))

def box36653_10_gram228 : Tree 11 := .close 53 0x542054104286408664a2425140515410408664a040a6a051a083a142a3864286a15464a2425154804286a68564a242514051548065204286a68564a2605242514051548065204286a685605240515480652064a8a6856052405154808250652082106052815021506520
private theorem box36653_10_gram228_checked : box36653_10_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram228_run (by decide +kernel)

def box36653_10_gram226 : Tree 11 := .split 2 0x60526520 0 5 (186420925855643) box36653_10_gram227 box36653_10_gram228
private theorem box36653_10_gram226_checked : box36653_10_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram226_run box36653_10_gram226_left_eq box36653_10_gram226_right_eq box36653_10_gram227_checked box36653_10_gram228_checked

def box36653_10_gram224 : Tree 11 := .split 4 0x6052405165a8a285 0 8 (23591716447107) box36653_10_gram225 box36653_10_gram226
private theorem box36653_10_gram224_checked : box36653_10_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram223_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram224_run box36653_10_gram224_left_eq box36653_10_gram224_right_eq box36653_10_gram225_checked box36653_10_gram226_checked

private theorem box36653_10_gram229_run : box36653_10_gram223_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram223_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram223_right

private def box36653_10_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram223_right 0 0 0 8 (23591716447107) false).map Grid.toRows)
private def box36653_10_gram229_left : Option (Grid 11) := box36653_10_gram229_leftRows.map Grid.ofRows
private theorem box36653_10_gram229_left_eq : splitChild? row36653Orientation.signs box36653_10_gram223_right 0 0 0 8 (23591716447107) false = box36653_10_gram229_left := by decide +kernel

private def box36653_10_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram223_right 0 0 0 8 (23591716447107) true).map Grid.toRows)
private def box36653_10_gram229_right : Option (Grid 11) := box36653_10_gram229_rightRows.map Grid.ofRows
private theorem box36653_10_gram229_right_eq : splitChild? row36653Orientation.signs box36653_10_gram223_right 0 0 0 8 (23591716447107) true = box36653_10_gram229_right := by decide +kernel

private def box36653_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram229_left.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480541054a6408664a0a6806520a685a085a05260526520a2856083408182508150))).map Grid.toRows)
private def box36653_10_gram230_run0 : Option (Grid 11) := box36653_10_gram230_run0Rows.map Grid.ofRows
private theorem box36653_10_gram230_run0_eq : (box36653_10_gram229_left.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480541054a6408664a0a6806520a685a085a05260526520a2856083408182508150)) = box36653_10_gram230_run0 := by decide +kernel

private def box36653_10_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram230_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480541054a6408664a0a6806520a685a085))).map Grid.toRows)
private def box36653_10_gram230_run8 : Option (Grid 11) := box36653_10_gram230_run8Rows.map Grid.ofRows
private theorem box36653_10_gram230_run8_eq : (box36653_10_gram230_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480541054a6408664a0a6806520a685a085)) = box36653_10_gram230_run8 := by decide +kernel

private def box36653_10_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram230_run8.bind (run row36653Orientation.signs 7 0x5420541042864086608440516480))).map Grid.toRows)
private def box36653_10_gram230_run16 : Option (Grid 11) := box36653_10_gram230_run16Rows.map Grid.ofRows
private theorem box36653_10_gram230_run16_eq : (box36653_10_gram230_run8.bind (run row36653Orientation.signs 7 0x5420541042864086608440516480)) = box36653_10_gram230_run16 := by decide +kernel

private theorem box36653_10_gram230_run : box36653_10_gram229_left.bind (run row36653Orientation.signs 23 0x5420541042864086608440516480541054a6408664a0a6806520a685a085a05260526520a2856083408182508150) = box36653_10_gram230_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x5420541042864086608440516480541054a6408664a0a6806520a685a085a05260526520a2856083408182508150 box36653_10_gram230_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x5420541042864086608440516480541054a6408664a0a6806520a685a085 box36653_10_gram230_run8_eq (box36653_10_gram230_run16_eq))

def box36653_10_gram230 : Tree 11 := .close 23 0x5420541042864086608440516480541054a6408664a0a6806520a685a085a05260526520a2856083408182508150
private theorem box36653_10_gram230_checked : box36653_10_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram229_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram230_run (by decide +kernel)

private def box36653_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram229_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_10_gram231_run0 : Option (Grid 11) := box36653_10_gram231_run0Rows.map Grid.ofRows
private theorem box36653_10_gram231_run0_eq : (box36653_10_gram229_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_10_gram231_run0 := by decide +kernel

private theorem box36653_10_gram231_run : box36653_10_gram229_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_10_gram231_run0 :=
  box36653_10_gram231_run0_eq

private def box36653_10_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram231_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram231_left : Option (Grid 11) := box36653_10_gram231_leftRows.map Grid.ofRows
private theorem box36653_10_gram231_left_eq : splitChild? row36653Orientation.signs box36653_10_gram231_run0 0 0 0 5 (186420925855643) false = box36653_10_gram231_left := by decide +kernel

private def box36653_10_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram231_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram231_right : Option (Grid 11) := box36653_10_gram231_rightRows.map Grid.ofRows
private theorem box36653_10_gram231_right_eq : splitChild? row36653Orientation.signs box36653_10_gram231_run0 0 0 0 5 (186420925855643) true = box36653_10_gram231_right := by decide +kernel

private def box36653_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram231_left.bind (run row36653Orientation.signs 8 0x63213210618481623162618461a2a1806120321064a8a685a285a0856582a0523180825081502150))).map Grid.toRows)
private def box36653_10_gram232_run0 : Option (Grid 11) := box36653_10_gram232_run0Rows.map Grid.ofRows
private theorem box36653_10_gram232_run0_eq : (box36653_10_gram231_left.bind (run row36653Orientation.signs 8 0x63213210618481623162618461a2a1806120321064a8a685a285a0856582a0523180825081502150)) = box36653_10_gram232_run0 := by decide +kernel

private def box36653_10_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram232_run0.bind (run row36653Orientation.signs 8 0x63213210618481623162618461a2a1806120321064a8a685))).map Grid.toRows)
private def box36653_10_gram232_run8 : Option (Grid 11) := box36653_10_gram232_run8Rows.map Grid.ofRows
private theorem box36653_10_gram232_run8_eq : (box36653_10_gram232_run0.bind (run row36653Orientation.signs 8 0x63213210618481623162618461a2a1806120321064a8a685)) = box36653_10_gram232_run8 := by decide +kernel

private def box36653_10_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram232_run8.bind (run row36653Orientation.signs 4 0x6321321061848162))).map Grid.toRows)
private def box36653_10_gram232_run16 : Option (Grid 11) := box36653_10_gram232_run16Rows.map Grid.ofRows
private theorem box36653_10_gram232_run16_eq : (box36653_10_gram232_run8.bind (run row36653Orientation.signs 4 0x6321321061848162)) = box36653_10_gram232_run16 := by decide +kernel

private theorem box36653_10_gram232_run : box36653_10_gram231_left.bind (run row36653Orientation.signs 20 0x63213210618481623162618461a2a1806120321064a8a685a285a0856582a0523180825081502150) = box36653_10_gram232_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x63213210618481623162618461a2a1806120321064a8a685a285a0856582a0523180825081502150 box36653_10_gram232_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x63213210618481623162618461a2a1806120321064a8a685 box36653_10_gram232_run8_eq (box36653_10_gram232_run16_eq))

def box36653_10_gram232 : Tree 11 := .close 20 0x63213210618481623162618461a2a1806120321064a8a685a285a0856582a0523180825081502150
private theorem box36653_10_gram232_checked : box36653_10_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram231_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram232_run (by decide +kernel)

private def box36653_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram231_right.bind (run row36653Orientation.signs 8 0x4051a085a052a685a285658282502150))).map Grid.toRows)
private def box36653_10_gram233_run0 : Option (Grid 11) := box36653_10_gram233_run0Rows.map Grid.ofRows
private theorem box36653_10_gram233_run0_eq : (box36653_10_gram231_right.bind (run row36653Orientation.signs 8 0x4051a085a052a685a285658282502150)) = box36653_10_gram233_run0 := by decide +kernel

private theorem box36653_10_gram233_run : box36653_10_gram231_right.bind (run row36653Orientation.signs 8 0x4051a085a052a685a285658282502150) = box36653_10_gram233_run0 :=
  box36653_10_gram233_run0_eq

private def box36653_10_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram233_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram233_left : Option (Grid 11) := box36653_10_gram233_leftRows.map Grid.ofRows
private theorem box36653_10_gram233_left_eq : splitChild? row36653Orientation.signs box36653_10_gram233_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram233_left := by decide +kernel

private def box36653_10_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram233_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram233_right : Option (Grid 11) := box36653_10_gram233_rightRows.map Grid.ofRows
private theorem box36653_10_gram233_right_eq : splitChild? row36653Orientation.signs box36653_10_gram233_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram233_right := by decide +kernel

private def box36653_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram233_left.bind (run row36653Orientation.signs 8 0x218681a5618461a2a1628162615264a0a180a685a285a0856184658264a082508150))).map Grid.toRows)
private def box36653_10_gram234_run0 : Option (Grid 11) := box36653_10_gram234_run0Rows.map Grid.ofRows
private theorem box36653_10_gram234_run0_eq : (box36653_10_gram233_left.bind (run row36653Orientation.signs 8 0x218681a5618461a2a1628162615264a0a180a685a285a0856184658264a082508150)) = box36653_10_gram234_run0 := by decide +kernel

private def box36653_10_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram234_run0.bind (run row36653Orientation.signs 8 0x218681a5618461a2a1628162615264a0a180))).map Grid.toRows)
private def box36653_10_gram234_run8 : Option (Grid 11) := box36653_10_gram234_run8Rows.map Grid.ofRows
private theorem box36653_10_gram234_run8_eq : (box36653_10_gram234_run0.bind (run row36653Orientation.signs 8 0x218681a5618461a2a1628162615264a0a180)) = box36653_10_gram234_run8 := by decide +kernel

private def box36653_10_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram234_run8.bind (run row36653Orientation.signs 1 0x2186))).map Grid.toRows)
private def box36653_10_gram234_run16 : Option (Grid 11) := box36653_10_gram234_run16Rows.map Grid.ofRows
private theorem box36653_10_gram234_run16_eq : (box36653_10_gram234_run8.bind (run row36653Orientation.signs 1 0x2186)) = box36653_10_gram234_run16 := by decide +kernel

private theorem box36653_10_gram234_run : box36653_10_gram233_left.bind (run row36653Orientation.signs 17 0x218681a5618461a2a1628162615264a0a180a685a285a0856184658264a082508150) = box36653_10_gram234_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x218681a5618461a2a1628162615264a0a180a685a285a0856184658264a082508150 box36653_10_gram234_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x218681a5618461a2a1628162615264a0a180 box36653_10_gram234_run8_eq (box36653_10_gram234_run16_eq))

def box36653_10_gram234 : Tree 11 := .close 17 0x218681a5618461a2a1628162615264a0a180a685a285a0856184658264a082508150
private theorem box36653_10_gram234_checked : box36653_10_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram234_run (by decide +kernel)

private def box36653_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram233_right.bind (run row36653Orientation.signs 8 0x218681a561a56184a162816264a0a1806120a685a28560a461846582408164a082508150))).map Grid.toRows)
private def box36653_10_gram235_run0 : Option (Grid 11) := box36653_10_gram235_run0Rows.map Grid.ofRows
private theorem box36653_10_gram235_run0_eq : (box36653_10_gram233_right.bind (run row36653Orientation.signs 8 0x218681a561a56184a162816264a0a1806120a685a28560a461846582408164a082508150)) = box36653_10_gram235_run0 := by decide +kernel

private def box36653_10_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram235_run0.bind (run row36653Orientation.signs 8 0x218681a561a56184a162816264a0a1806120a685))).map Grid.toRows)
private def box36653_10_gram235_run8 : Option (Grid 11) := box36653_10_gram235_run8Rows.map Grid.ofRows
private theorem box36653_10_gram235_run8_eq : (box36653_10_gram235_run0.bind (run row36653Orientation.signs 8 0x218681a561a56184a162816264a0a1806120a685)) = box36653_10_gram235_run8 := by decide +kernel

private def box36653_10_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram235_run8.bind (run row36653Orientation.signs 2 0x218681a5))).map Grid.toRows)
private def box36653_10_gram235_run16 : Option (Grid 11) := box36653_10_gram235_run16Rows.map Grid.ofRows
private theorem box36653_10_gram235_run16_eq : (box36653_10_gram235_run8.bind (run row36653Orientation.signs 2 0x218681a5)) = box36653_10_gram235_run16 := by decide +kernel

private theorem box36653_10_gram235_run : box36653_10_gram233_right.bind (run row36653Orientation.signs 18 0x218681a561a56184a162816264a0a1806120a685a28560a461846582408164a082508150) = box36653_10_gram235_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x218681a561a56184a162816264a0a1806120a685a28560a461846582408164a082508150 box36653_10_gram235_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x218681a561a56184a162816264a0a1806120a685 box36653_10_gram235_run8_eq (box36653_10_gram235_run16_eq))

def box36653_10_gram235 : Tree 11 := .close 18 0x218681a561a56184a162816264a0a1806120a685a28560a461846582408164a082508150
private theorem box36653_10_gram235_checked : box36653_10_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram233_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram235_run (by decide +kernel)

def box36653_10_gram233 : Tree 11 := .split 8 0x4051a085a052a685a285658282502150 5 8 (-111268983051704) box36653_10_gram234 box36653_10_gram235
private theorem box36653_10_gram233_checked : box36653_10_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram231_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram233_run box36653_10_gram233_left_eq box36653_10_gram233_right_eq box36653_10_gram234_checked box36653_10_gram235_checked

def box36653_10_gram231 : Tree 11 := .split 2 0xa2858250 0 5 (186420925855643) box36653_10_gram232 box36653_10_gram233
private theorem box36653_10_gram231_checked : box36653_10_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram229_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram231_run box36653_10_gram231_left_eq box36653_10_gram231_right_eq box36653_10_gram232_checked box36653_10_gram233_checked

def box36653_10_gram229 : Tree 11 := .split 0 0x0 0 8 (23591716447107) box36653_10_gram230 box36653_10_gram231
private theorem box36653_10_gram229_checked : box36653_10_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram223_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram229_run box36653_10_gram229_left_eq box36653_10_gram229_right_eq box36653_10_gram230_checked box36653_10_gram231_checked

def box36653_10_gram223 : Tree 11 := .split 0 0x0 5 8 (-123794306852361) box36653_10_gram224 box36653_10_gram229
private theorem box36653_10_gram223_checked : box36653_10_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram211_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram223_run box36653_10_gram223_left_eq box36653_10_gram223_right_eq box36653_10_gram224_checked box36653_10_gram229_checked

def box36653_10_gram211 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram212 box36653_10_gram223
private theorem box36653_10_gram211_checked : box36653_10_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram211_run box36653_10_gram211_left_eq box36653_10_gram211_right_eq box36653_10_gram212_checked box36653_10_gram223_checked

def box36653_10_gram207 : Tree 11 := .split 1 0xa083 5 8 (-148844954453674) box36653_10_gram208 box36653_10_gram211
theorem box36653_10_gram207_checked : box36653_10_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram206_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram207_run box36653_10_gram207_left_eq box36653_10_gram207_right_eq box36653_10_gram208_checked box36653_10_gram211_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
