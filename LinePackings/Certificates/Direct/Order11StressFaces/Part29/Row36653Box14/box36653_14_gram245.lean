module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram244_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram245_run0 : Option (Grid 11) := box36653_14_gram245_run0Rows.map Grid.ofRows
private theorem box36653_14_gram245_run0_eq : (box36653_14_gram244_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram245_run0 := by decide +kernel

private theorem box36653_14_gram245_run : box36653_14_gram244_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram245_run0 :=
  box36653_14_gram245_run0_eq

private def box36653_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram245_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram245_left : Option (Grid 11) := box36653_14_gram245_leftRows.map Grid.ofRows
private theorem box36653_14_gram245_left_eq : splitChild? row36653Orientation.signs box36653_14_gram245_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram245_left := by decide +kernel

private def box36653_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram245_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram245_right : Option (Grid 11) := box36653_14_gram245_rightRows.map Grid.ofRows
private theorem box36653_14_gram245_right_eq : splitChild? row36653Orientation.signs box36653_14_gram245_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram245_right := by decide +kernel

private def box36653_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram245_left.bind (run row36653Orientation.signs 5 0x6184405165a854a881a5))).map Grid.toRows)
private def box36653_14_gram246_run0 : Option (Grid 11) := box36653_14_gram246_run0Rows.map Grid.ofRows
private theorem box36653_14_gram246_run0_eq : (box36653_14_gram245_left.bind (run row36653Orientation.signs 5 0x6184405165a854a881a5)) = box36653_14_gram246_run0 := by decide +kernel

private theorem box36653_14_gram246_run : box36653_14_gram245_left.bind (run row36653Orientation.signs 5 0x6184405165a854a881a5) = box36653_14_gram246_run0 :=
  box36653_14_gram246_run0_eq

private def box36653_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram246_run0 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram246_left : Option (Grid 11) := box36653_14_gram246_leftRows.map Grid.ofRows
private theorem box36653_14_gram246_left_eq : splitChild? row36653Orientation.signs box36653_14_gram246_run0 0 0 0 5 (176009099206376) false = box36653_14_gram246_left := by decide +kernel

private def box36653_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram246_run0 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram246_right : Option (Grid 11) := box36653_14_gram246_rightRows.map Grid.ofRows
private theorem box36653_14_gram246_right_eq : splitChild? row36653Orientation.signs box36653_14_gram246_run0 0 0 0 5 (176009099206376) true = box36653_14_gram246_right := by decide +kernel

private def box36653_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram246_left.bind (run row36653Orientation.signs 8 0x1086619491849864816480644051648061806450814054104086605264a06520a685a05260526520a2856120821060522150))).map Grid.toRows)
private def box36653_14_gram247_run0 : Option (Grid 11) := box36653_14_gram247_run0Rows.map Grid.ofRows
private theorem box36653_14_gram247_run0_eq : (box36653_14_gram246_left.bind (run row36653Orientation.signs 8 0x1086619491849864816480644051648061806450814054104086605264a06520a685a05260526520a2856120821060522150)) = box36653_14_gram247_run0 := by decide +kernel

private def box36653_14_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram247_run0.bind (run row36653Orientation.signs 8 0x1086619491849864816480644051648061806450814054104086605264a06520a685))).map Grid.toRows)
private def box36653_14_gram247_run8 : Option (Grid 11) := box36653_14_gram247_run8Rows.map Grid.ofRows
private theorem box36653_14_gram247_run8_eq : (box36653_14_gram247_run0.bind (run row36653Orientation.signs 8 0x1086619491849864816480644051648061806450814054104086605264a06520a685)) = box36653_14_gram247_run8 := by decide +kernel

private def box36653_14_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram247_run8.bind (run row36653Orientation.signs 8 0x108661949184986481648064405164806180))).map Grid.toRows)
private def box36653_14_gram247_run16 : Option (Grid 11) := box36653_14_gram247_run16Rows.map Grid.ofRows
private theorem box36653_14_gram247_run16_eq : (box36653_14_gram247_run8.bind (run row36653Orientation.signs 8 0x108661949184986481648064405164806180)) = box36653_14_gram247_run16 := by decide +kernel

private def box36653_14_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram247_run16.bind (run row36653Orientation.signs 1 0x1086))).map Grid.toRows)
private def box36653_14_gram247_run24 : Option (Grid 11) := box36653_14_gram247_run24Rows.map Grid.ofRows
private theorem box36653_14_gram247_run24_eq : (box36653_14_gram247_run16.bind (run row36653Orientation.signs 1 0x1086)) = box36653_14_gram247_run24 := by decide +kernel

private theorem box36653_14_gram247_run : box36653_14_gram246_left.bind (run row36653Orientation.signs 25 0x1086619491849864816480644051648061806450814054104086605264a06520a685a05260526520a2856120821060522150) = box36653_14_gram247_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x1086619491849864816480644051648061806450814054104086605264a06520a685a05260526520a2856120821060522150 box36653_14_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x1086619491849864816480644051648061806450814054104086605264a06520a685 box36653_14_gram247_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x108661949184986481648064405164806180 box36653_14_gram247_run16_eq (box36653_14_gram247_run24_eq)))

def box36653_14_gram247 : Tree 11 := .close 25 0x1086619491849864816480644051648061806450814054104086605264a06520a685a05260526520a2856120821060522150
private theorem box36653_14_gram247_checked : box36653_14_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram246_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram247_run (by decide +kernel)

private def box36653_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram246_right.bind (run row36653Orientation.signs 8 0x64a8a6856052652060526520605265206120605240512150))).map Grid.toRows)
private def box36653_14_gram248_run0 : Option (Grid 11) := box36653_14_gram248_run0Rows.map Grid.ofRows
private theorem box36653_14_gram248_run0_eq : (box36653_14_gram246_right.bind (run row36653Orientation.signs 8 0x64a8a6856052652060526520605265206120605240512150)) = box36653_14_gram248_run0 := by decide +kernel

private def box36653_14_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram248_run0.bind (run row36653Orientation.signs 4 0x64a8a68560526520))).map Grid.toRows)
private def box36653_14_gram248_run8 : Option (Grid 11) := box36653_14_gram248_run8Rows.map Grid.ofRows
private theorem box36653_14_gram248_run8_eq : (box36653_14_gram248_run0.bind (run row36653Orientation.signs 4 0x64a8a68560526520)) = box36653_14_gram248_run8 := by decide +kernel

private theorem box36653_14_gram248_run : box36653_14_gram246_right.bind (run row36653Orientation.signs 12 0x64a8a6856052652060526520605265206120605240512150) = box36653_14_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x64a8a6856052652060526520605265206120605240512150 box36653_14_gram248_run0_eq (box36653_14_gram248_run8_eq)

private def box36653_14_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram248_run8 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram248_left : Option (Grid 11) := box36653_14_gram248_leftRows.map Grid.ofRows
private theorem box36653_14_gram248_left_eq : splitChild? row36653Orientation.signs box36653_14_gram248_run8 0 0 0 8 (28069434922940) false = box36653_14_gram248_left := by decide +kernel

private def box36653_14_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram248_run8 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram248_right : Option (Grid 11) := box36653_14_gram248_rightRows.map Grid.ofRows
private theorem box36653_14_gram248_right_eq : splitChild? row36653Orientation.signs box36653_14_gram248_run8 0 0 0 8 (28069434922940) true = box36653_14_gram248_right := by decide +kernel

private def box36653_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram248_left.bind (run row36653Orientation.signs 7 0x6493436164806380438061803180))).map Grid.toRows)
private def box36653_14_gram249_run0 : Option (Grid 11) := box36653_14_gram249_run0Rows.map Grid.ofRows
private theorem box36653_14_gram249_run0_eq : (box36653_14_gram248_left.bind (run row36653Orientation.signs 7 0x6493436164806380438061803180)) = box36653_14_gram249_run0 := by decide +kernel

private theorem box36653_14_gram249_run : box36653_14_gram248_left.bind (run row36653Orientation.signs 7 0x6493436164806380438061803180) = box36653_14_gram249_run0 :=
  box36653_14_gram249_run0_eq

def box36653_14_gram249 : Tree 11 := .close 7 0x6493436164806380438061803180
private theorem box36653_14_gram249_checked : box36653_14_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram249_run (by decide +kernel)

private def box36653_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram248_right.bind (run row36653Orientation.signs 8 0x64806430408560524051548043806520))).map Grid.toRows)
private def box36653_14_gram250_run0 : Option (Grid 11) := box36653_14_gram250_run0Rows.map Grid.ofRows
private theorem box36653_14_gram250_run0_eq : (box36653_14_gram248_right.bind (run row36653Orientation.signs 8 0x64806430408560524051548043806520)) = box36653_14_gram250_run0 := by decide +kernel

private theorem box36653_14_gram250_run : box36653_14_gram248_right.bind (run row36653Orientation.signs 8 0x64806430408560524051548043806520) = box36653_14_gram250_run0 :=
  box36653_14_gram250_run0_eq

def box36653_14_gram250 : Tree 11 := .close 8 0x64806430408560524051548043806520
private theorem box36653_14_gram250_checked : box36653_14_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram250_run (by decide +kernel)

def box36653_14_gram248 : Tree 11 := .split 12 0x64a8a6856052652060526520605265206120605240512150 0 8 (28069434922940) box36653_14_gram249 box36653_14_gram250
private theorem box36653_14_gram248_checked : box36653_14_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram248_run box36653_14_gram248_left_eq box36653_14_gram248_right_eq box36653_14_gram249_checked box36653_14_gram250_checked

def box36653_14_gram246 : Tree 11 := .split 5 0x6184405165a854a881a5 0 5 (176009099206376) box36653_14_gram247 box36653_14_gram248
private theorem box36653_14_gram246_checked : box36653_14_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram245_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram246_run box36653_14_gram246_left_eq box36653_14_gram246_right_eq box36653_14_gram247_checked box36653_14_gram248_checked

private theorem box36653_14_gram251_run : box36653_14_gram245_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram245_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram245_right

private def box36653_14_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram245_right 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram251_left : Option (Grid 11) := box36653_14_gram251_leftRows.map Grid.ofRows
private theorem box36653_14_gram251_left_eq : splitChild? row36653Orientation.signs box36653_14_gram245_right 0 0 0 5 (176009099206376) false = box36653_14_gram251_left := by decide +kernel

private def box36653_14_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram245_right 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram251_right : Option (Grid 11) := box36653_14_gram251_rightRows.map Grid.ofRows
private theorem box36653_14_gram251_right_eq : splitChild? row36653Orientation.signs box36653_14_gram245_right 0 0 0 5 (176009099206376) true = box36653_14_gram251_right := by decide +kernel

private def box36653_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram251_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram252_run0 : Option (Grid 11) := box36653_14_gram252_run0Rows.map Grid.ofRows
private theorem box36653_14_gram252_run0_eq : (box36653_14_gram251_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram252_run0 := by decide +kernel

private theorem box36653_14_gram252_run : box36653_14_gram251_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram252_run0 :=
  box36653_14_gram252_run0_eq

private def box36653_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram252_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram252_left : Option (Grid 11) := box36653_14_gram252_leftRows.map Grid.ofRows
private theorem box36653_14_gram252_left_eq : splitChild? row36653Orientation.signs box36653_14_gram252_run0 0 0 0 8 (28069434922940) false = box36653_14_gram252_left := by decide +kernel

private def box36653_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram252_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram252_right : Option (Grid 11) := box36653_14_gram252_rightRows.map Grid.ofRows
private theorem box36653_14_gram252_right_eq : splitChild? row36653Orientation.signs box36653_14_gram252_run0 0 0 0 8 (28069434922940) true = box36653_14_gram252_right := by decide +kernel

private def box36653_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram252_left.bind (run row36653Orientation.signs 5 0x652061206032a0836083))).map Grid.toRows)
private def box36653_14_gram253_run0 : Option (Grid 11) := box36653_14_gram253_run0Rows.map Grid.ofRows
private theorem box36653_14_gram253_run0_eq : (box36653_14_gram252_left.bind (run row36653Orientation.signs 5 0x652061206032a0836083)) = box36653_14_gram253_run0 := by decide +kernel

private theorem box36653_14_gram253_run : box36653_14_gram252_left.bind (run row36653Orientation.signs 5 0x652061206032a0836083) = box36653_14_gram253_run0 :=
  box36653_14_gram253_run0_eq

private def box36653_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram253_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram253_left : Option (Grid 11) := box36653_14_gram253_leftRows.map Grid.ofRows
private theorem box36653_14_gram253_left_eq : splitChild? row36653Orientation.signs box36653_14_gram253_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram253_left := by decide +kernel

private def box36653_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram253_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram253_right : Option (Grid 11) := box36653_14_gram253_rightRows.map Grid.ofRows
private theorem box36653_14_gram253_right_eq : splitChild? row36653Orientation.signs box36653_14_gram253_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram253_right := by decide +kernel

private def box36653_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram253_left.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a0526052405165a864a854a8a685a285618482508150))).map Grid.toRows)
private def box36653_14_gram254_run0 : Option (Grid 11) := box36653_14_gram254_run0Rows.map Grid.ofRows
private theorem box36653_14_gram254_run0_eq : (box36653_14_gram253_left.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a0526052405165a864a854a8a685a285618482508150)) = box36653_14_gram254_run0 := by decide +kernel

private def box36653_14_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram254_run0.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a05260524051))).map Grid.toRows)
private def box36653_14_gram254_run8 : Option (Grid 11) := box36653_14_gram254_run8Rows.map Grid.ofRows
private theorem box36653_14_gram254_run8_eq : (box36653_14_gram254_run0.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a05260524051)) = box36653_14_gram254_run8 := by decide +kernel

private def box36653_14_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram254_run8.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120))).map Grid.toRows)
private def box36653_14_gram254_run16 : Option (Grid 11) := box36653_14_gram254_run16Rows.map Grid.ofRows
private theorem box36653_14_gram254_run16_eq : (box36653_14_gram254_run8.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120)) = box36653_14_gram254_run16 := by decide +kernel

private def box36653_14_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram254_run16.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164))).map Grid.toRows)
private def box36653_14_gram254_run24 : Option (Grid 11) := box36653_14_gram254_run24Rows.map Grid.ofRows
private theorem box36653_14_gram254_run24_eq : (box36653_14_gram254_run16.bind (run row36653Orientation.signs 8 0x50212140421042a621864086a265826565a460a461848164)) = box36653_14_gram254_run24 := by decide +kernel

private def box36653_14_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram254_run24.bind (run row36653Orientation.signs 4 0x50212140421042a6))).map Grid.toRows)
private def box36653_14_gram254_run32 : Option (Grid 11) := box36653_14_gram254_run32Rows.map Grid.ofRows
private theorem box36653_14_gram254_run32_eq : (box36653_14_gram254_run24.bind (run row36653Orientation.signs 4 0x50212140421042a6)) = box36653_14_gram254_run32 := by decide +kernel

private theorem box36653_14_gram254_run : box36653_14_gram253_left.bind (run row36653Orientation.signs 36 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a0526052405165a864a854a8a685a285618482508150) = box36653_14_gram254_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a0526052405165a864a854a8a685a285618482508150 box36653_14_gram254_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a05260524051 box36653_14_gram254_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120 box36653_14_gram254_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x50212140421042a621864086a265826565a460a461848164 box36653_14_gram254_run24_eq (box36653_14_gram254_run32_eq))))

def box36653_14_gram254 : Tree 11 := .close 36 0x50212140421042a621864086a265826565a460a461848164a06360524051a6806480a36065206120541064a84086a685a085a0526052405165a864a854a8a685a285618482508150
private theorem box36653_14_gram254_checked : box36653_14_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram253_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram254_run (by decide +kernel)

private def box36653_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram253_right.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150))).map Grid.toRows)
private def box36653_14_gram255_run0 : Option (Grid 11) := box36653_14_gram255_run0Rows.map Grid.ofRows
private theorem box36653_14_gram255_run0_eq : (box36653_14_gram253_right.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150)) = box36653_14_gram255_run0 := by decide +kernel

private def box36653_14_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132))).map Grid.toRows)
private def box36653_14_gram255_run8 : Option (Grid 11) := box36653_14_gram255_run8Rows.map Grid.ofRows
private theorem box36653_14_gram255_run8_eq : (box36653_14_gram255_run0.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132)) = box36653_14_gram255_run8 := by decide +kernel

private def box36653_14_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run8.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a365))).map Grid.toRows)
private def box36653_14_gram255_run16 : Option (Grid 11) := box36653_14_gram255_run16Rows.map Grid.ofRows
private theorem box36653_14_gram255_run16_eq : (box36653_14_gram255_run8.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a365)) = box36653_14_gram255_run16 := by decide +kernel

private def box36653_14_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run16.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1))).map Grid.toRows)
private def box36653_14_gram255_run24 : Option (Grid 11) := box36653_14_gram255_run24Rows.map Grid.ofRows
private theorem box36653_14_gram255_run24_eq : (box36653_14_gram255_run16.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1)) = box36653_14_gram255_run24 := by decide +kernel

private def box36653_14_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run24.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a4))).map Grid.toRows)
private def box36653_14_gram255_run32 : Option (Grid 11) := box36653_14_gram255_run32Rows.map Grid.ofRows
private theorem box36653_14_gram255_run32_eq : (box36653_14_gram255_run24.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a4)) = box36653_14_gram255_run32 := by decide +kernel

private def box36653_14_gram255_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run32.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6))).map Grid.toRows)
private def box36653_14_gram255_run40 : Option (Grid 11) := box36653_14_gram255_run40Rows.map Grid.ofRows
private theorem box36653_14_gram255_run40_eq : (box36653_14_gram255_run32.bind (run row36653Orientation.signs 8 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6)) = box36653_14_gram255_run40 := by decide +kernel

private def box36653_14_gram255_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run40.bind (run row36653Orientation.signs 8 0x5420541042864086608460524051648065205410))).map Grid.toRows)
private def box36653_14_gram255_run48 : Option (Grid 11) := box36653_14_gram255_run48Rows.map Grid.ofRows
private theorem box36653_14_gram255_run48_eq : (box36653_14_gram255_run40.bind (run row36653Orientation.signs 8 0x5420541042864086608460524051648065205410)) = box36653_14_gram255_run48 := by decide +kernel

private def box36653_14_gram255_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram255_run48.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_14_gram255_run56 : Option (Grid 11) := box36653_14_gram255_run56Rows.map Grid.ofRows
private theorem box36653_14_gram255_run56_eq : (box36653_14_gram255_run48.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_14_gram255_run56 := by decide +kernel

private theorem box36653_14_gram255_run : box36653_14_gram253_right.bind (run row36653Orientation.signs 58 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150) = box36653_14_gram255_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150 box36653_14_gram255_run0_eq (run_from_eq row36653Orientation.signs 8 42 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132 box36653_14_gram255_run8_eq (run_from_eq row36653Orientation.signs 8 34 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a365 box36653_14_gram255_run16_eq (run_from_eq row36653Orientation.signs 8 26 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1 box36653_14_gram255_run24_eq (run_from_eq row36653Orientation.signs 8 18 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a4 box36653_14_gram255_run32_eq (run_from_eq row36653Orientation.signs 8 10 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6 box36653_14_gram255_run40_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042864086608460524051648065205410 box36653_14_gram255_run48_eq (box36653_14_gram255_run56_eq)))))))

def box36653_14_gram255 : Tree 11 := .close 58 0x542054104286408660846052405164806520541054a64086a685605260514051652054a6a68561a46052605164806520a16561a460514051a16561a464a1a165618464a1a680a16561846052653264a853a8a3656532a680a18053a8a085a365a0526132603253103210a685a285318082508150
private theorem box36653_14_gram255_checked : box36653_14_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram253_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram255_run (by decide +kernel)

def box36653_14_gram253 : Tree 11 := .split 5 0x652061206032a0836083 5 8 (-126695877778564) box36653_14_gram254 box36653_14_gram255
private theorem box36653_14_gram253_checked : box36653_14_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram252_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram253_run box36653_14_gram253_left_eq box36653_14_gram253_right_eq box36653_14_gram254_checked box36653_14_gram255_checked

private def box36653_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram252_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram256_run0 : Option (Grid 11) := box36653_14_gram256_run0Rows.map Grid.ofRows
private theorem box36653_14_gram256_run0_eq : (box36653_14_gram252_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram256_run0 := by decide +kernel

private theorem box36653_14_gram256_run : box36653_14_gram252_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram256_run0 :=
  box36653_14_gram256_run0_eq

private def box36653_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram256_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram256_left : Option (Grid 11) := box36653_14_gram256_leftRows.map Grid.ofRows
private theorem box36653_14_gram256_left_eq : splitChild? row36653Orientation.signs box36653_14_gram256_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram256_left := by decide +kernel

private def box36653_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram256_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram256_right : Option (Grid 11) := box36653_14_gram256_rightRows.map Grid.ofRows
private theorem box36653_14_gram256_right_eq : splitChild? row36653Orientation.signs box36653_14_gram256_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram256_right := by decide +kernel

private def box36653_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram256_left.bind (run row36653Orientation.signs 5 0x6052405165a854a8a285))).map Grid.toRows)
private def box36653_14_gram257_run0 : Option (Grid 11) := box36653_14_gram257_run0Rows.map Grid.ofRows
private theorem box36653_14_gram257_run0_eq : (box36653_14_gram256_left.bind (run row36653Orientation.signs 5 0x6052405165a854a8a285)) = box36653_14_gram257_run0 := by decide +kernel

private theorem box36653_14_gram257_run : box36653_14_gram256_left.bind (run row36653Orientation.signs 5 0x6052405165a854a8a285) = box36653_14_gram257_run0 :=
  box36653_14_gram257_run0_eq

private def box36653_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram257_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram257_left : Option (Grid 11) := box36653_14_gram257_leftRows.map Grid.ofRows
private theorem box36653_14_gram257_left_eq : splitChild? row36653Orientation.signs box36653_14_gram257_run0 0 0 0 5 (163680793849423) false = box36653_14_gram257_left := by decide +kernel

private def box36653_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram257_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram257_right : Option (Grid 11) := box36653_14_gram257_rightRows.map Grid.ofRows
private theorem box36653_14_gram257_right_eq : splitChild? row36653Orientation.signs box36653_14_gram257_run0 0 0 0 5 (163680793849423) true = box36653_14_gram257_right := by decide +kernel

private def box36653_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram257_left.bind (run row36653Orientation.signs 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a6856582a052605231808250815021506520))).map Grid.toRows)
private def box36653_14_gram258_run0 : Option (Grid 11) := box36653_14_gram258_run0Rows.map Grid.ofRows
private theorem box36653_14_gram258_run0_eq : (box36653_14_gram257_left.bind (run row36653Orientation.signs 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a6856582a052605231808250815021506520)) = box36653_14_gram258_run0 := by decide +kernel

private def box36653_14_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram258_run0.bind (run row36653Orientation.signs 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a685))).map Grid.toRows)
private def box36653_14_gram258_run8 : Option (Grid 11) := box36653_14_gram258_run8Rows.map Grid.ofRows
private theorem box36653_14_gram258_run8_eq : (box36653_14_gram258_run0.bind (run row36653Orientation.signs 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a685)) = box36653_14_gram258_run8 := by decide +kernel

private def box36653_14_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram258_run8.bind (run row36653Orientation.signs 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a083))).map Grid.toRows)
private def box36653_14_gram258_run16 : Option (Grid 11) := box36653_14_gram258_run16Rows.map Grid.ofRows
private theorem box36653_14_gram258_run16_eq : (box36653_14_gram258_run8.bind (run row36653Orientation.signs 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a083)) = box36653_14_gram258_run16 := by decide +kernel

private def box36653_14_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram258_run16.bind (run row36653Orientation.signs 8 0x612060a461848164a063605261323261))).map Grid.toRows)
private def box36653_14_gram258_run24 : Option (Grid 11) := box36653_14_gram258_run24Rows.map Grid.ofRows
private theorem box36653_14_gram258_run24_eq : (box36653_14_gram258_run16.bind (run row36653Orientation.signs 8 0x612060a461848164a063605261323261)) = box36653_14_gram258_run24 := by decide +kernel

private theorem box36653_14_gram258_run : box36653_14_gram257_left.bind (run row36653Orientation.signs 32 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a6856582a052605231808250815021506520) = box36653_14_gram258_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a6856582a052605231808250815021506520 box36653_14_gram258_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a685 box36653_14_gram258_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a083 box36653_14_gram258_run16_eq (box36653_14_gram258_run24_eq)))

def box36653_14_gram258 : Tree 11 := .close 32 0x612060a461848164a06360526132326164a0a68031606510a085a0656184a0836052613264a0658061203210a386a6856582a052605231808250815021506520
private theorem box36653_14_gram258_checked : box36653_14_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram257_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram258_run (by decide +kernel)

private def box36653_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram257_right.bind (run row36653Orientation.signs 8 0xa68561846520612064a8a685a0526052815021506520))).map Grid.toRows)
private def box36653_14_gram259_run0 : Option (Grid 11) := box36653_14_gram259_run0Rows.map Grid.ofRows
private theorem box36653_14_gram259_run0_eq : (box36653_14_gram257_right.bind (run row36653Orientation.signs 8 0xa68561846520612064a8a685a0526052815021506520)) = box36653_14_gram259_run0 := by decide +kernel

private def box36653_14_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram259_run0.bind (run row36653Orientation.signs 3 0xa68561846520))).map Grid.toRows)
private def box36653_14_gram259_run8 : Option (Grid 11) := box36653_14_gram259_run8Rows.map Grid.ofRows
private theorem box36653_14_gram259_run8_eq : (box36653_14_gram259_run0.bind (run row36653Orientation.signs 3 0xa68561846520)) = box36653_14_gram259_run8 := by decide +kernel

private theorem box36653_14_gram259_run : box36653_14_gram257_right.bind (run row36653Orientation.signs 11 0xa68561846520612064a8a685a0526052815021506520) = box36653_14_gram259_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa68561846520612064a8a685a0526052815021506520 box36653_14_gram259_run0_eq (box36653_14_gram259_run8_eq)

private def box36653_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram259_run8 0 0 0 8 (40397740279893) false).map Grid.toRows)
private def box36653_14_gram259_left : Option (Grid 11) := box36653_14_gram259_leftRows.map Grid.ofRows
private theorem box36653_14_gram259_left_eq : splitChild? row36653Orientation.signs box36653_14_gram259_run8 0 0 0 8 (40397740279893) false = box36653_14_gram259_left := by decide +kernel

private def box36653_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram259_run8 0 0 0 8 (40397740279893) true).map Grid.toRows)
private def box36653_14_gram259_right : Option (Grid 11) := box36653_14_gram259_rightRows.map Grid.ofRows
private theorem box36653_14_gram259_right_eq : splitChild? row36653Orientation.signs box36653_14_gram259_run8 0 0 0 8 (40397740279893) true = box36653_14_gram259_right := by decide +kernel

private def box36653_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram259_left.bind (run row36653Orientation.signs 8 0x61848162613264a0a6803210a085a065618460836582318082508150))).map Grid.toRows)
private def box36653_14_gram260_run0 : Option (Grid 11) := box36653_14_gram260_run0Rows.map Grid.ofRows
private theorem box36653_14_gram260_run0_eq : (box36653_14_gram259_left.bind (run row36653Orientation.signs 8 0x61848162613264a0a6803210a085a065618460836582318082508150)) = box36653_14_gram260_run0 := by decide +kernel

private def box36653_14_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram260_run0.bind (run row36653Orientation.signs 6 0x61848162613264a0a6803210))).map Grid.toRows)
private def box36653_14_gram260_run8 : Option (Grid 11) := box36653_14_gram260_run8Rows.map Grid.ofRows
private theorem box36653_14_gram260_run8_eq : (box36653_14_gram260_run0.bind (run row36653Orientation.signs 6 0x61848162613264a0a6803210)) = box36653_14_gram260_run8 := by decide +kernel

private theorem box36653_14_gram260_run : box36653_14_gram259_left.bind (run row36653Orientation.signs 14 0x61848162613264a0a6803210a085a065618460836582318082508150) = box36653_14_gram260_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x61848162613264a0a6803210a085a065618460836582318082508150 box36653_14_gram260_run0_eq (box36653_14_gram260_run8_eq)

def box36653_14_gram260 : Tree 11 := .close 14 0x61848162613264a0a6803210a085a065618460836582318082508150
private theorem box36653_14_gram260_checked : box36653_14_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram259_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram260_run (by decide +kernel)

private def box36653_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram259_right.bind (run row36653Orientation.signs 8 0x8032826132616184643143806180318082508150))).map Grid.toRows)
private def box36653_14_gram261_run0 : Option (Grid 11) := box36653_14_gram261_run0Rows.map Grid.ofRows
private theorem box36653_14_gram261_run0_eq : (box36653_14_gram259_right.bind (run row36653Orientation.signs 8 0x8032826132616184643143806180318082508150)) = box36653_14_gram261_run0 := by decide +kernel

private def box36653_14_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram261_run0.bind (run row36653Orientation.signs 2 0x80328261))).map Grid.toRows)
private def box36653_14_gram261_run8 : Option (Grid 11) := box36653_14_gram261_run8Rows.map Grid.ofRows
private theorem box36653_14_gram261_run8_eq : (box36653_14_gram261_run0.bind (run row36653Orientation.signs 2 0x80328261)) = box36653_14_gram261_run8 := by decide +kernel

private theorem box36653_14_gram261_run : box36653_14_gram259_right.bind (run row36653Orientation.signs 10 0x8032826132616184643143806180318082508150) = box36653_14_gram261_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8032826132616184643143806180318082508150 box36653_14_gram261_run0_eq (box36653_14_gram261_run8_eq)

def box36653_14_gram261 : Tree 11 := .close 10 0x8032826132616184643143806180318082508150
private theorem box36653_14_gram261_checked : box36653_14_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram259_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram261_run (by decide +kernel)

def box36653_14_gram259 : Tree 11 := .split 11 0xa68561846520612064a8a685a0526052815021506520 0 8 (40397740279893) box36653_14_gram260 box36653_14_gram261
private theorem box36653_14_gram259_checked : box36653_14_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram257_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram259_run box36653_14_gram259_left_eq box36653_14_gram259_right_eq box36653_14_gram260_checked box36653_14_gram261_checked

def box36653_14_gram257 : Tree 11 := .split 5 0x6052405165a854a8a285 0 5 (163680793849423) box36653_14_gram258 box36653_14_gram259
private theorem box36653_14_gram257_checked : box36653_14_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram257_run box36653_14_gram257_left_eq box36653_14_gram257_right_eq box36653_14_gram258_checked box36653_14_gram259_checked

private def box36653_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram256_right.bind (run row36653Orientation.signs 6 0xa083a380a085a052a2858250))).map Grid.toRows)
private def box36653_14_gram262_run0 : Option (Grid 11) := box36653_14_gram262_run0Rows.map Grid.ofRows
private theorem box36653_14_gram262_run0_eq : (box36653_14_gram256_right.bind (run row36653Orientation.signs 6 0xa083a380a085a052a2858250)) = box36653_14_gram262_run0 := by decide +kernel

private theorem box36653_14_gram262_run : box36653_14_gram256_right.bind (run row36653Orientation.signs 6 0xa083a380a085a052a2858250) = box36653_14_gram262_run0 :=
  box36653_14_gram262_run0_eq

private def box36653_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram262_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram262_left : Option (Grid 11) := box36653_14_gram262_leftRows.map Grid.ofRows
private theorem box36653_14_gram262_left_eq : splitChild? row36653Orientation.signs box36653_14_gram262_run0 0 0 0 5 (163680793849423) false = box36653_14_gram262_left := by decide +kernel

private def box36653_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram262_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram262_right : Option (Grid 11) := box36653_14_gram262_rightRows.map Grid.ofRows
private theorem box36653_14_gram262_right_eq : splitChild? row36653Orientation.signs box36653_14_gram262_run0 0 0 0 5 (163680793849423) true = box36653_14_gram262_right := by decide +kernel

private def box36653_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram262_left.bind (run row36653Orientation.signs 8 0x632132503150321053a8a365618461a264a05380a18061205310a685a2856582603240813180825081502150))).map Grid.toRows)
private def box36653_14_gram263_run0 : Option (Grid 11) := box36653_14_gram263_run0Rows.map Grid.ofRows
private theorem box36653_14_gram263_run0_eq : (box36653_14_gram262_left.bind (run row36653Orientation.signs 8 0x632132503150321053a8a365618461a264a05380a18061205310a685a2856582603240813180825081502150)) = box36653_14_gram263_run0 := by decide +kernel

private def box36653_14_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram263_run0.bind (run row36653Orientation.signs 8 0x632132503150321053a8a365618461a264a05380a18061205310a685))).map Grid.toRows)
private def box36653_14_gram263_run8 : Option (Grid 11) := box36653_14_gram263_run8Rows.map Grid.ofRows
private theorem box36653_14_gram263_run8_eq : (box36653_14_gram263_run0.bind (run row36653Orientation.signs 8 0x632132503150321053a8a365618461a264a05380a18061205310a685)) = box36653_14_gram263_run8 := by decide +kernel

private def box36653_14_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram263_run8.bind (run row36653Orientation.signs 6 0x632132503150321053a8a365))).map Grid.toRows)
private def box36653_14_gram263_run16 : Option (Grid 11) := box36653_14_gram263_run16Rows.map Grid.ofRows
private theorem box36653_14_gram263_run16_eq : (box36653_14_gram263_run8.bind (run row36653Orientation.signs 6 0x632132503150321053a8a365)) = box36653_14_gram263_run16 := by decide +kernel

private theorem box36653_14_gram263_run : box36653_14_gram262_left.bind (run row36653Orientation.signs 22 0x632132503150321053a8a365618461a264a05380a18061205310a685a2856582603240813180825081502150) = box36653_14_gram263_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x632132503150321053a8a365618461a264a05380a18061205310a685a2856582603240813180825081502150 box36653_14_gram263_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x632132503150321053a8a365618461a264a05380a18061205310a685 box36653_14_gram263_run8_eq (box36653_14_gram263_run16_eq))

def box36653_14_gram263 : Tree 11 := .close 22 0x632132503150321053a8a365618461a264a05380a18061205310a685a2856582603240813180825081502150
private theorem box36653_14_gram263_checked : box36653_14_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram263_run (by decide +kernel)

private def box36653_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram262_right.bind (run row36653Orientation.signs 8 0x632132106184816231626132618461a26152321064a8a6856582a1803180825081502150))).map Grid.toRows)
private def box36653_14_gram264_run0 : Option (Grid 11) := box36653_14_gram264_run0Rows.map Grid.ofRows
private theorem box36653_14_gram264_run0_eq : (box36653_14_gram262_right.bind (run row36653Orientation.signs 8 0x632132106184816231626132618461a26152321064a8a6856582a1803180825081502150)) = box36653_14_gram264_run0 := by decide +kernel

private def box36653_14_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram264_run0.bind (run row36653Orientation.signs 8 0x632132106184816231626132618461a261523210))).map Grid.toRows)
private def box36653_14_gram264_run8 : Option (Grid 11) := box36653_14_gram264_run8Rows.map Grid.ofRows
private theorem box36653_14_gram264_run8_eq : (box36653_14_gram264_run0.bind (run row36653Orientation.signs 8 0x632132106184816231626132618461a261523210)) = box36653_14_gram264_run8 := by decide +kernel

private def box36653_14_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram264_run8.bind (run row36653Orientation.signs 2 0x63213210))).map Grid.toRows)
private def box36653_14_gram264_run16 : Option (Grid 11) := box36653_14_gram264_run16Rows.map Grid.ofRows
private theorem box36653_14_gram264_run16_eq : (box36653_14_gram264_run8.bind (run row36653Orientation.signs 2 0x63213210)) = box36653_14_gram264_run16 := by decide +kernel

private theorem box36653_14_gram264_run : box36653_14_gram262_right.bind (run row36653Orientation.signs 18 0x632132106184816231626132618461a26152321064a8a6856582a1803180825081502150) = box36653_14_gram264_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x632132106184816231626132618461a26152321064a8a6856582a1803180825081502150 box36653_14_gram264_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x632132106184816231626132618461a261523210 box36653_14_gram264_run8_eq (box36653_14_gram264_run16_eq))

def box36653_14_gram264 : Tree 11 := .close 18 0x632132106184816231626132618461a26152321064a8a6856582a1803180825081502150
private theorem box36653_14_gram264_checked : box36653_14_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram264_run (by decide +kernel)

def box36653_14_gram262 : Tree 11 := .split 6 0xa083a380a085a052a2858250 0 5 (163680793849423) box36653_14_gram263 box36653_14_gram264
private theorem box36653_14_gram262_checked : box36653_14_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram262_run box36653_14_gram262_left_eq box36653_14_gram262_right_eq box36653_14_gram263_checked box36653_14_gram264_checked

def box36653_14_gram256 : Tree 11 := .split 1 0xa083 5 8 (-126695877778564) box36653_14_gram257 box36653_14_gram262
private theorem box36653_14_gram256_checked : box36653_14_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram252_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram256_run box36653_14_gram256_left_eq box36653_14_gram256_right_eq box36653_14_gram257_checked box36653_14_gram262_checked

def box36653_14_gram252 : Tree 11 := .split 1 0x2150 0 8 (28069434922940) box36653_14_gram253 box36653_14_gram256
private theorem box36653_14_gram252_checked : box36653_14_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram251_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram252_run box36653_14_gram252_left_eq box36653_14_gram252_right_eq box36653_14_gram253_checked box36653_14_gram256_checked

private def box36653_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram251_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram265_run0 : Option (Grid 11) := box36653_14_gram265_run0Rows.map Grid.ofRows
private theorem box36653_14_gram265_run0_eq : (box36653_14_gram251_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram265_run0 := by decide +kernel

private theorem box36653_14_gram265_run : box36653_14_gram251_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram265_run0 :=
  box36653_14_gram265_run0_eq

private def box36653_14_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram265_run0 0 0 0 8 (28069434922940) false).map Grid.toRows)
private def box36653_14_gram265_left : Option (Grid 11) := box36653_14_gram265_leftRows.map Grid.ofRows
private theorem box36653_14_gram265_left_eq : splitChild? row36653Orientation.signs box36653_14_gram265_run0 0 0 0 8 (28069434922940) false = box36653_14_gram265_left := by decide +kernel

private def box36653_14_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram265_run0 0 0 0 8 (28069434922940) true).map Grid.toRows)
private def box36653_14_gram265_right : Option (Grid 11) := box36653_14_gram265_rightRows.map Grid.ofRows
private theorem box36653_14_gram265_right_eq : splitChild? row36653Orientation.signs box36653_14_gram265_run0 0 0 0 8 (28069434922940) true = box36653_14_gram265_right := by decide +kernel

private def box36653_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram265_left.bind (run row36653Orientation.signs 8 0x61206520605265206052652060326083))).map Grid.toRows)
private def box36653_14_gram266_run0 : Option (Grid 11) := box36653_14_gram266_run0Rows.map Grid.ofRows
private theorem box36653_14_gram266_run0_eq : (box36653_14_gram265_left.bind (run row36653Orientation.signs 8 0x61206520605265206052652060326083)) = box36653_14_gram266_run0 := by decide +kernel

private theorem box36653_14_gram266_run : box36653_14_gram265_left.bind (run row36653Orientation.signs 8 0x61206520605265206052652060326083) = box36653_14_gram266_run0 :=
  box36653_14_gram266_run0_eq

private def box36653_14_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram266_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram266_left : Option (Grid 11) := box36653_14_gram266_leftRows.map Grid.ofRows
private theorem box36653_14_gram266_left_eq : splitChild? row36653Orientation.signs box36653_14_gram266_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram266_left := by decide +kernel

private def box36653_14_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram266_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram266_right : Option (Grid 11) := box36653_14_gram266_rightRows.map Grid.ofRows
private theorem box36653_14_gram266_right_eq : splitChild? row36653Orientation.signs box36653_14_gram266_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram266_right := by decide +kernel

private def box36653_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram266_left.bind (run row36653Orientation.signs 8 0x2086826565a460848064a654605240516480652054104086a6856052405165a864a854a8a685))).map Grid.toRows)
private def box36653_14_gram267_run0 : Option (Grid 11) := box36653_14_gram267_run0Rows.map Grid.ofRows
private theorem box36653_14_gram267_run0_eq : (box36653_14_gram266_left.bind (run row36653Orientation.signs 8 0x2086826565a460848064a654605240516480652054104086a6856052405165a864a854a8a685)) = box36653_14_gram267_run0 := by decide +kernel

private def box36653_14_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram267_run0.bind (run row36653Orientation.signs 8 0x2086826565a460848064a65460524051648065205410))).map Grid.toRows)
private def box36653_14_gram267_run8 : Option (Grid 11) := box36653_14_gram267_run8Rows.map Grid.ofRows
private theorem box36653_14_gram267_run8_eq : (box36653_14_gram267_run0.bind (run row36653Orientation.signs 8 0x2086826565a460848064a65460524051648065205410)) = box36653_14_gram267_run8 := by decide +kernel

private def box36653_14_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram267_run8.bind (run row36653Orientation.signs 3 0x2086826565a4))).map Grid.toRows)
private def box36653_14_gram267_run16 : Option (Grid 11) := box36653_14_gram267_run16Rows.map Grid.ofRows
private theorem box36653_14_gram267_run16_eq : (box36653_14_gram267_run8.bind (run row36653Orientation.signs 3 0x2086826565a4)) = box36653_14_gram267_run16 := by decide +kernel

private theorem box36653_14_gram267_run : box36653_14_gram266_left.bind (run row36653Orientation.signs 19 0x2086826565a460848064a654605240516480652054104086a6856052405165a864a854a8a685) = box36653_14_gram267_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x2086826565a460848064a654605240516480652054104086a6856052405165a864a854a8a685 box36653_14_gram267_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x2086826565a460848064a65460524051648065205410 box36653_14_gram267_run8_eq (box36653_14_gram267_run16_eq))

def box36653_14_gram267 : Tree 11 := .close 19 0x2086826565a460848064a654605240516480652054104086a6856052405165a864a854a8a685
private theorem box36653_14_gram267_checked : box36653_14_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram266_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram267_run (by decide +kernel)

private def box36653_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram266_right.bind (run row36653Orientation.signs 7 0x64a04051a680a085a062a685a285))).map Grid.toRows)
private def box36653_14_gram268_run0 : Option (Grid 11) := box36653_14_gram268_run0Rows.map Grid.ofRows
private theorem box36653_14_gram268_run0_eq : (box36653_14_gram266_right.bind (run row36653Orientation.signs 7 0x64a04051a680a085a062a685a285)) = box36653_14_gram268_run0 := by decide +kernel

private theorem box36653_14_gram268_run : box36653_14_gram266_right.bind (run row36653Orientation.signs 7 0x64a04051a680a085a062a685a285) = box36653_14_gram268_run0 :=
  box36653_14_gram268_run0_eq

private def box36653_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram268_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram268_left : Option (Grid 11) := box36653_14_gram268_leftRows.map Grid.ofRows
private theorem box36653_14_gram268_left_eq : splitChild? row36653Orientation.signs box36653_14_gram268_run0 0 0 0 5 (188337404563329) false = box36653_14_gram268_left := by decide +kernel

private def box36653_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram268_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram268_right : Option (Grid 11) := box36653_14_gram268_rightRows.map Grid.ofRows
private theorem box36653_14_gram268_right_eq : splitChild? row36653Orientation.signs box36653_14_gram268_run0 0 0 0 5 (188337404563329) true = box36653_14_gram268_right := by decide +kernel

private def box36653_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram268_left.bind (run row36653Orientation.signs 8 0x60323261605163216520321061843180815061502150))).map Grid.toRows)
private def box36653_14_gram269_run0 : Option (Grid 11) := box36653_14_gram269_run0Rows.map Grid.ofRows
private theorem box36653_14_gram269_run0_eq : (box36653_14_gram268_left.bind (run row36653Orientation.signs 8 0x60323261605163216520321061843180815061502150)) = box36653_14_gram269_run0 := by decide +kernel

private def box36653_14_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram269_run0.bind (run row36653Orientation.signs 3 0x603232616051))).map Grid.toRows)
private def box36653_14_gram269_run8 : Option (Grid 11) := box36653_14_gram269_run8Rows.map Grid.ofRows
private theorem box36653_14_gram269_run8_eq : (box36653_14_gram269_run0.bind (run row36653Orientation.signs 3 0x603232616051)) = box36653_14_gram269_run8 := by decide +kernel

private theorem box36653_14_gram269_run : box36653_14_gram268_left.bind (run row36653Orientation.signs 11 0x60323261605163216520321061843180815061502150) = box36653_14_gram269_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60323261605163216520321061843180815061502150 box36653_14_gram269_run0_eq (box36653_14_gram269_run8_eq)

def box36653_14_gram269 : Tree 11 := .close 11 0x60323261605163216520321061843180815061502150
private theorem box36653_14_gram269_checked : box36653_14_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram269_run (by decide +kernel)

private def box36653_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram268_right.bind (run row36653Orientation.signs 8 0x61a56184a1628162613264a0a680a18065203210a285a08561846152605231808250815021506520))).map Grid.toRows)
private def box36653_14_gram270_run0 : Option (Grid 11) := box36653_14_gram270_run0Rows.map Grid.ofRows
private theorem box36653_14_gram270_run0_eq : (box36653_14_gram268_right.bind (run row36653Orientation.signs 8 0x61a56184a1628162613264a0a680a18065203210a285a08561846152605231808250815021506520)) = box36653_14_gram270_run0 := by decide +kernel

private def box36653_14_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram270_run0.bind (run row36653Orientation.signs 8 0x61a56184a1628162613264a0a680a18065203210a285a085))).map Grid.toRows)
private def box36653_14_gram270_run8 : Option (Grid 11) := box36653_14_gram270_run8Rows.map Grid.ofRows
private theorem box36653_14_gram270_run8_eq : (box36653_14_gram270_run0.bind (run row36653Orientation.signs 8 0x61a56184a1628162613264a0a680a18065203210a285a085)) = box36653_14_gram270_run8 := by decide +kernel

private def box36653_14_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram270_run8.bind (run row36653Orientation.signs 4 0x61a56184a1628162))).map Grid.toRows)
private def box36653_14_gram270_run16 : Option (Grid 11) := box36653_14_gram270_run16Rows.map Grid.ofRows
private theorem box36653_14_gram270_run16_eq : (box36653_14_gram270_run8.bind (run row36653Orientation.signs 4 0x61a56184a1628162)) = box36653_14_gram270_run16 := by decide +kernel

private theorem box36653_14_gram270_run : box36653_14_gram268_right.bind (run row36653Orientation.signs 20 0x61a56184a1628162613264a0a680a18065203210a285a08561846152605231808250815021506520) = box36653_14_gram270_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x61a56184a1628162613264a0a680a18065203210a285a08561846152605231808250815021506520 box36653_14_gram270_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x61a56184a1628162613264a0a680a18065203210a285a085 box36653_14_gram270_run8_eq (box36653_14_gram270_run16_eq))

def box36653_14_gram270 : Tree 11 := .close 20 0x61a56184a1628162613264a0a680a18065203210a285a08561846152605231808250815021506520
private theorem box36653_14_gram270_checked : box36653_14_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram268_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram270_run (by decide +kernel)

def box36653_14_gram268 : Tree 11 := .split 7 0x64a04051a680a085a062a685a285 0 5 (188337404563329) box36653_14_gram269 box36653_14_gram270
private theorem box36653_14_gram268_checked : box36653_14_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram266_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram268_run box36653_14_gram268_left_eq box36653_14_gram268_right_eq box36653_14_gram269_checked box36653_14_gram270_checked

def box36653_14_gram266 : Tree 11 := .split 8 0x61206520605265206052652060326083 5 8 (-126695877778564) box36653_14_gram267 box36653_14_gram268
private theorem box36653_14_gram266_checked : box36653_14_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram265_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram266_run box36653_14_gram266_left_eq box36653_14_gram266_right_eq box36653_14_gram267_checked box36653_14_gram268_checked

private theorem box36653_14_gram271_run : box36653_14_gram265_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram265_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram265_right

private def box36653_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram265_right 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram271_left : Option (Grid 11) := box36653_14_gram271_leftRows.map Grid.ofRows
private theorem box36653_14_gram271_left_eq : splitChild? row36653Orientation.signs box36653_14_gram265_right 0 0 5 8 (-126695877778564) false = box36653_14_gram271_left := by decide +kernel

private def box36653_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram265_right 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram271_right : Option (Grid 11) := box36653_14_gram271_rightRows.map Grid.ofRows
private theorem box36653_14_gram271_right_eq : splitChild? row36653Orientation.signs box36653_14_gram265_right 0 0 5 8 (-126695877778564) true = box36653_14_gram271_right := by decide +kernel

private def box36653_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram271_left.bind (run row36653Orientation.signs 2 0x65a8a285))).map Grid.toRows)
private def box36653_14_gram272_run0 : Option (Grid 11) := box36653_14_gram272_run0Rows.map Grid.ofRows
private theorem box36653_14_gram272_run0_eq : (box36653_14_gram271_left.bind (run row36653Orientation.signs 2 0x65a8a285)) = box36653_14_gram272_run0 := by decide +kernel

private theorem box36653_14_gram272_run : box36653_14_gram271_left.bind (run row36653Orientation.signs 2 0x65a8a285) = box36653_14_gram272_run0 :=
  box36653_14_gram272_run0_eq

private def box36653_14_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram272_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram272_left : Option (Grid 11) := box36653_14_gram272_leftRows.map Grid.ofRows
private theorem box36653_14_gram272_left_eq : splitChild? row36653Orientation.signs box36653_14_gram272_run0 0 0 0 5 (188337404563329) false = box36653_14_gram272_left := by decide +kernel

private def box36653_14_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram272_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram272_right : Option (Grid 11) := box36653_14_gram272_rightRows.map Grid.ofRows
private theorem box36653_14_gram272_right_eq : splitChild? row36653Orientation.signs box36653_14_gram272_run0 0 0 0 5 (188337404563329) true = box36653_14_gram272_right := by decide +kernel

private def box36653_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram272_left.bind (run row36653Orientation.signs 8 0x6520612064a8a685605265206052652060522150))).map Grid.toRows)
private def box36653_14_gram273_run0 : Option (Grid 11) := box36653_14_gram273_run0Rows.map Grid.ofRows
private theorem box36653_14_gram273_run0_eq : (box36653_14_gram272_left.bind (run row36653Orientation.signs 8 0x6520612064a8a685605265206052652060522150)) = box36653_14_gram273_run0 := by decide +kernel

private def box36653_14_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram273_run0.bind (run row36653Orientation.signs 2 0x65206120))).map Grid.toRows)
private def box36653_14_gram273_run8 : Option (Grid 11) := box36653_14_gram273_run8Rows.map Grid.ofRows
private theorem box36653_14_gram273_run8_eq : (box36653_14_gram273_run0.bind (run row36653Orientation.signs 2 0x65206120)) = box36653_14_gram273_run8 := by decide +kernel

private theorem box36653_14_gram273_run : box36653_14_gram272_left.bind (run row36653Orientation.signs 10 0x6520612064a8a685605265206052652060522150) = box36653_14_gram273_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6520612064a8a685605265206052652060522150 box36653_14_gram273_run0_eq (box36653_14_gram273_run8_eq)

private def box36653_14_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram273_run8 0 0 0 8 (40397740279893) false).map Grid.toRows)
private def box36653_14_gram273_left : Option (Grid 11) := box36653_14_gram273_leftRows.map Grid.ofRows
private theorem box36653_14_gram273_left_eq : splitChild? row36653Orientation.signs box36653_14_gram273_run8 0 0 0 8 (40397740279893) false = box36653_14_gram273_left := by decide +kernel

private def box36653_14_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram273_run8 0 0 0 8 (40397740279893) true).map Grid.toRows)
private def box36653_14_gram273_right : Option (Grid 11) := box36653_14_gram273_rightRows.map Grid.ofRows
private theorem box36653_14_gram273_right_eq : splitChild? row36653Orientation.signs box36653_14_gram273_run8 0 0 0 8 (40397740279893) true = box36653_14_gram273_right := by decide +kernel

private def box36653_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram273_left.bind (run row36653Orientation.signs 8 0x80328261326161806184605264314380652064a8a685618460836582613240513280318082508150))).map Grid.toRows)
private def box36653_14_gram274_run0 : Option (Grid 11) := box36653_14_gram274_run0Rows.map Grid.ofRows
private theorem box36653_14_gram274_run0_eq : (box36653_14_gram273_left.bind (run row36653Orientation.signs 8 0x80328261326161806184605264314380652064a8a685618460836582613240513280318082508150)) = box36653_14_gram274_run0 := by decide +kernel

private def box36653_14_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram274_run0.bind (run row36653Orientation.signs 8 0x80328261326161806184605264314380652064a8a6856184))).map Grid.toRows)
private def box36653_14_gram274_run8 : Option (Grid 11) := box36653_14_gram274_run8Rows.map Grid.ofRows
private theorem box36653_14_gram274_run8_eq : (box36653_14_gram274_run0.bind (run row36653Orientation.signs 8 0x80328261326161806184605264314380652064a8a6856184)) = box36653_14_gram274_run8 := by decide +kernel

private def box36653_14_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram274_run8.bind (run row36653Orientation.signs 4 0x8032826132616180))).map Grid.toRows)
private def box36653_14_gram274_run16 : Option (Grid 11) := box36653_14_gram274_run16Rows.map Grid.ofRows
private theorem box36653_14_gram274_run16_eq : (box36653_14_gram274_run8.bind (run row36653Orientation.signs 4 0x8032826132616180)) = box36653_14_gram274_run16 := by decide +kernel

private theorem box36653_14_gram274_run : box36653_14_gram273_left.bind (run row36653Orientation.signs 20 0x80328261326161806184605264314380652064a8a685618460836582613240513280318082508150) = box36653_14_gram274_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x80328261326161806184605264314380652064a8a685618460836582613240513280318082508150 box36653_14_gram274_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x80328261326161806184605264314380652064a8a6856184 box36653_14_gram274_run8_eq (box36653_14_gram274_run16_eq))

def box36653_14_gram274 : Tree 11 := .close 20 0x80328261326161806184605264314380652064a8a685618460836582613240513280318082508150
private theorem box36653_14_gram274_checked : box36653_14_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram273_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram274_run (by decide +kernel)

private def box36653_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram273_right.bind (run row36653Orientation.signs 8 0x4380618440516431548043806184405164315480438061844051548040854051618031808150))).map Grid.toRows)
private def box36653_14_gram275_run0 : Option (Grid 11) := box36653_14_gram275_run0Rows.map Grid.ofRows
private theorem box36653_14_gram275_run0_eq : (box36653_14_gram273_right.bind (run row36653Orientation.signs 8 0x4380618440516431548043806184405164315480438061844051548040854051618031808150)) = box36653_14_gram275_run0 := by decide +kernel

private def box36653_14_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram275_run0.bind (run row36653Orientation.signs 8 0x43806184405164315480438061844051643154804380))).map Grid.toRows)
private def box36653_14_gram275_run8 : Option (Grid 11) := box36653_14_gram275_run8Rows.map Grid.ofRows
private theorem box36653_14_gram275_run8_eq : (box36653_14_gram275_run0.bind (run row36653Orientation.signs 8 0x43806184405164315480438061844051643154804380)) = box36653_14_gram275_run8 := by decide +kernel

private def box36653_14_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram275_run8.bind (run row36653Orientation.signs 3 0x438061844051))).map Grid.toRows)
private def box36653_14_gram275_run16 : Option (Grid 11) := box36653_14_gram275_run16Rows.map Grid.ofRows
private theorem box36653_14_gram275_run16_eq : (box36653_14_gram275_run8.bind (run row36653Orientation.signs 3 0x438061844051)) = box36653_14_gram275_run16 := by decide +kernel

private theorem box36653_14_gram275_run : box36653_14_gram273_right.bind (run row36653Orientation.signs 19 0x4380618440516431548043806184405164315480438061844051548040854051618031808150) = box36653_14_gram275_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4380618440516431548043806184405164315480438061844051548040854051618031808150 box36653_14_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x43806184405164315480438061844051643154804380 box36653_14_gram275_run8_eq (box36653_14_gram275_run16_eq))

private def box36653_14_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram275_run16 0 0 5 8 (-139024183135517) false).map Grid.toRows)
private def box36653_14_gram275_left : Option (Grid 11) := box36653_14_gram275_leftRows.map Grid.ofRows
private theorem box36653_14_gram275_left_eq : splitChild? row36653Orientation.signs box36653_14_gram275_run16 0 0 5 8 (-139024183135517) false = box36653_14_gram275_left := by decide +kernel

private def box36653_14_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram275_run16 0 0 5 8 (-139024183135517) true).map Grid.toRows)
private def box36653_14_gram275_right : Option (Grid 11) := box36653_14_gram275_rightRows.map Grid.ofRows
private theorem box36653_14_gram275_right_eq : splitChild? row36653Orientation.signs box36653_14_gram275_run16 0 0 5 8 (-139024183135517) true = box36653_14_gram275_right := by decide +kernel

private def box36653_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram275_left.bind (run row36653Orientation.signs 8 0x6084605240514021648065205410421065a842a642864086a685a2854085605240516431658054806180318082508150))).map Grid.toRows)
private def box36653_14_gram276_run0 : Option (Grid 11) := box36653_14_gram276_run0Rows.map Grid.ofRows
private theorem box36653_14_gram276_run0_eq : (box36653_14_gram275_left.bind (run row36653Orientation.signs 8 0x6084605240514021648065205410421065a842a642864086a685a2854085605240516431658054806180318082508150)) = box36653_14_gram276_run0 := by decide +kernel

private def box36653_14_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram276_run0.bind (run row36653Orientation.signs 8 0x6084605240514021648065205410421065a842a642864086a685a28540856052))).map Grid.toRows)
private def box36653_14_gram276_run8 : Option (Grid 11) := box36653_14_gram276_run8Rows.map Grid.ofRows
private theorem box36653_14_gram276_run8_eq : (box36653_14_gram276_run0.bind (run row36653Orientation.signs 8 0x6084605240514021648065205410421065a842a642864086a685a28540856052)) = box36653_14_gram276_run8 := by decide +kernel

private def box36653_14_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram276_run8.bind (run row36653Orientation.signs 8 0x60846052405140216480652054104210))).map Grid.toRows)
private def box36653_14_gram276_run16 : Option (Grid 11) := box36653_14_gram276_run16Rows.map Grid.ofRows
private theorem box36653_14_gram276_run16_eq : (box36653_14_gram276_run8.bind (run row36653Orientation.signs 8 0x60846052405140216480652054104210)) = box36653_14_gram276_run16 := by decide +kernel

private theorem box36653_14_gram276_run : box36653_14_gram275_left.bind (run row36653Orientation.signs 24 0x6084605240514021648065205410421065a842a642864086a685a2854085605240516431658054806180318082508150) = box36653_14_gram276_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x6084605240514021648065205410421065a842a642864086a685a2854085605240516431658054806180318082508150 box36653_14_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6084605240514021648065205410421065a842a642864086a685a28540856052 box36653_14_gram276_run8_eq (box36653_14_gram276_run16_eq))

def box36653_14_gram276 : Tree 11 := .close 24 0x6084605240514021648065205410421065a842a642864086a685a2854085605240516431658054806180318082508150
private theorem box36653_14_gram276_checked : box36653_14_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram275_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram276_run (by decide +kernel)

private def box36653_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram275_right.bind (run row36653Orientation.signs 8 0x5210218661846132643132806180318082508150))).map Grid.toRows)
private def box36653_14_gram277_run0 : Option (Grid 11) := box36653_14_gram277_run0Rows.map Grid.ofRows
private theorem box36653_14_gram277_run0_eq : (box36653_14_gram275_right.bind (run row36653Orientation.signs 8 0x5210218661846132643132806180318082508150)) = box36653_14_gram277_run0 := by decide +kernel

private def box36653_14_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram277_run0.bind (run row36653Orientation.signs 2 0x52102186))).map Grid.toRows)
private def box36653_14_gram277_run8 : Option (Grid 11) := box36653_14_gram277_run8Rows.map Grid.ofRows
private theorem box36653_14_gram277_run8_eq : (box36653_14_gram277_run0.bind (run row36653Orientation.signs 2 0x52102186)) = box36653_14_gram277_run8 := by decide +kernel

private theorem box36653_14_gram277_run : box36653_14_gram275_right.bind (run row36653Orientation.signs 10 0x5210218661846132643132806180318082508150) = box36653_14_gram277_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5210218661846132643132806180318082508150 box36653_14_gram277_run0_eq (box36653_14_gram277_run8_eq)

def box36653_14_gram277 : Tree 11 := .close 10 0x5210218661846132643132806180318082508150
private theorem box36653_14_gram277_checked : box36653_14_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram275_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram277_run (by decide +kernel)

def box36653_14_gram275 : Tree 11 := .split 19 0x4380618440516431548043806184405164315480438061844051548040854051618031808150 5 8 (-139024183135517) box36653_14_gram276 box36653_14_gram277
private theorem box36653_14_gram275_checked : box36653_14_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram273_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram275_run box36653_14_gram275_left_eq box36653_14_gram275_right_eq box36653_14_gram276_checked box36653_14_gram277_checked

def box36653_14_gram273 : Tree 11 := .split 10 0x6520612064a8a685605265206052652060522150 0 8 (40397740279893) box36653_14_gram274 box36653_14_gram275
private theorem box36653_14_gram273_checked : box36653_14_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram272_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram273_run box36653_14_gram273_left_eq box36653_14_gram273_right_eq box36653_14_gram274_checked box36653_14_gram275_checked

private def box36653_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram272_right.bind (run row36653Orientation.signs 8 0x605240515480652060524051652060522150))).map Grid.toRows)
private def box36653_14_gram278_run0 : Option (Grid 11) := box36653_14_gram278_run0Rows.map Grid.ofRows
private theorem box36653_14_gram278_run0_eq : (box36653_14_gram272_right.bind (run row36653Orientation.signs 8 0x605240515480652060524051652060522150)) = box36653_14_gram278_run0 := by decide +kernel

private def box36653_14_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram278_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_14_gram278_run8 : Option (Grid 11) := box36653_14_gram278_run8Rows.map Grid.ofRows
private theorem box36653_14_gram278_run8_eq : (box36653_14_gram278_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_14_gram278_run8 := by decide +kernel

private theorem box36653_14_gram278_run : box36653_14_gram272_right.bind (run row36653Orientation.signs 9 0x605240515480652060524051652060522150) = box36653_14_gram278_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605240515480652060524051652060522150 box36653_14_gram278_run0_eq (box36653_14_gram278_run8_eq)

private def box36653_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram278_run8 0 0 0 8 (40397740279893) false).map Grid.toRows)
private def box36653_14_gram278_left : Option (Grid 11) := box36653_14_gram278_leftRows.map Grid.ofRows
private theorem box36653_14_gram278_left_eq : splitChild? row36653Orientation.signs box36653_14_gram278_run8 0 0 0 8 (40397740279893) false = box36653_14_gram278_left := by decide +kernel

private def box36653_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram278_run8 0 0 0 8 (40397740279893) true).map Grid.toRows)
private def box36653_14_gram278_right : Option (Grid 11) := box36653_14_gram278_rightRows.map Grid.ofRows
private theorem box36653_14_gram278_right_eq : splitChild? row36653Orientation.signs box36653_14_gram278_run8 0 0 0 8 (40397740279893) true = box36653_14_gram278_right := by decide +kernel

private def box36653_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram278_left.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086a685645360525480438065205310608360524051548053803180825081506520))).map Grid.toRows)
private def box36653_14_gram279_run0 : Option (Grid 11) := box36653_14_gram279_run0Rows.map Grid.ofRows
private theorem box36653_14_gram279_run0_eq : (box36653_14_gram278_left.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086a685645360525480438065205310608360524051548053803180825081506520)) = box36653_14_gram279_run0 := by decide +kernel

private def box36653_14_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram279_run0.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086a6856453605254804380652053106083))).map Grid.toRows)
private def box36653_14_gram279_run8 : Option (Grid 11) := box36653_14_gram279_run8Rows.map Grid.ofRows
private theorem box36653_14_gram279_run8_eq : (box36653_14_gram279_run0.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086a6856453605254804380652053106083)) = box36653_14_gram279_run8 := by decide +kernel

private def box36653_14_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram279_run8.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086))).map Grid.toRows)
private def box36653_14_gram279_run16 : Option (Grid 11) := box36653_14_gram279_run16Rows.map Grid.ofRows
private theorem box36653_14_gram279_run16_eq : (box36653_14_gram279_run8.bind (run row36653Orientation.signs 8 0x5042425140515041541042a642864086)) = box36653_14_gram279_run16 := by decide +kernel

private theorem box36653_14_gram279_run : box36653_14_gram278_left.bind (run row36653Orientation.signs 24 0x5042425140515041541042a642864086a685645360525480438065205310608360524051548053803180825081506520) = box36653_14_gram279_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5042425140515041541042a642864086a685645360525480438065205310608360524051548053803180825081506520 box36653_14_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5042425140515041541042a642864086a6856453605254804380652053106083 box36653_14_gram279_run8_eq (box36653_14_gram279_run16_eq))

def box36653_14_gram279 : Tree 11 := .close 24 0x5042425140515041541042a642864086a685645360525480438065205310608360524051548053803180825081506520
private theorem box36653_14_gram279_checked : box36653_14_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram278_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram279_run (by decide +kernel)

private def box36653_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram278_right.bind (run row36653Orientation.signs 8 0x408660846052405165806480645065205410408660846453405154804380531040856052405154805380318081506520))).map Grid.toRows)
private def box36653_14_gram280_run0 : Option (Grid 11) := box36653_14_gram280_run0Rows.map Grid.ofRows
private theorem box36653_14_gram280_run0_eq : (box36653_14_gram278_right.bind (run row36653Orientation.signs 8 0x408660846052405165806480645065205410408660846453405154804380531040856052405154805380318081506520)) = box36653_14_gram280_run0 := by decide +kernel

private def box36653_14_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram280_run0.bind (run row36653Orientation.signs 8 0x4086608460524051658064806450652054104086608464534051548043805310))).map Grid.toRows)
private def box36653_14_gram280_run8 : Option (Grid 11) := box36653_14_gram280_run8Rows.map Grid.ofRows
private theorem box36653_14_gram280_run8_eq : (box36653_14_gram280_run0.bind (run row36653Orientation.signs 8 0x4086608460524051658064806450652054104086608464534051548043805310)) = box36653_14_gram280_run8 := by decide +kernel

private def box36653_14_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram280_run8.bind (run row36653Orientation.signs 8 0x40866084605240516580648064506520))).map Grid.toRows)
private def box36653_14_gram280_run16 : Option (Grid 11) := box36653_14_gram280_run16Rows.map Grid.ofRows
private theorem box36653_14_gram280_run16_eq : (box36653_14_gram280_run8.bind (run row36653Orientation.signs 8 0x40866084605240516580648064506520)) = box36653_14_gram280_run16 := by decide +kernel

private theorem box36653_14_gram280_run : box36653_14_gram278_right.bind (run row36653Orientation.signs 24 0x408660846052405165806480645065205410408660846453405154804380531040856052405154805380318081506520) = box36653_14_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x408660846052405165806480645065205410408660846453405154804380531040856052405154805380318081506520 box36653_14_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4086608460524051658064806450652054104086608464534051548043805310 box36653_14_gram280_run8_eq (box36653_14_gram280_run16_eq))

def box36653_14_gram280 : Tree 11 := .close 24 0x408660846052405165806480645065205410408660846453405154804380531040856052405154805380318081506520
private theorem box36653_14_gram280_checked : box36653_14_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram278_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram280_run (by decide +kernel)

def box36653_14_gram278 : Tree 11 := .split 9 0x605240515480652060524051652060522150 0 8 (40397740279893) box36653_14_gram279 box36653_14_gram280
private theorem box36653_14_gram278_checked : box36653_14_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram272_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram278_run box36653_14_gram278_left_eq box36653_14_gram278_right_eq box36653_14_gram279_checked box36653_14_gram280_checked

def box36653_14_gram272 : Tree 11 := .split 2 0x65a8a285 0 5 (188337404563329) box36653_14_gram273 box36653_14_gram278
private theorem box36653_14_gram272_checked : box36653_14_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram272_run box36653_14_gram272_left_eq box36653_14_gram272_right_eq box36653_14_gram273_checked box36653_14_gram278_checked

private theorem box36653_14_gram281_run : box36653_14_gram271_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram271_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram271_right

private def box36653_14_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram271_right 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram281_left : Option (Grid 11) := box36653_14_gram281_leftRows.map Grid.ofRows
private theorem box36653_14_gram281_left_eq : splitChild? row36653Orientation.signs box36653_14_gram271_right 0 0 0 5 (188337404563329) false = box36653_14_gram281_left := by decide +kernel

private def box36653_14_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram271_right 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram281_right : Option (Grid 11) := box36653_14_gram281_rightRows.map Grid.ofRows
private theorem box36653_14_gram281_right_eq : splitChild? row36653Orientation.signs box36653_14_gram271_right 0 0 0 5 (188337404563329) true = box36653_14_gram281_right := by decide +kernel

private def box36653_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram281_left.bind (run row36653Orientation.signs 8 0x40516120a085a05264a8a685a285658282502150))).map Grid.toRows)
private def box36653_14_gram282_run0 : Option (Grid 11) := box36653_14_gram282_run0Rows.map Grid.ofRows
private theorem box36653_14_gram282_run0_eq : (box36653_14_gram281_left.bind (run row36653Orientation.signs 8 0x40516120a085a05264a8a685a285658282502150)) = box36653_14_gram282_run0 := by decide +kernel

private def box36653_14_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram282_run0.bind (run row36653Orientation.signs 2 0x40516120))).map Grid.toRows)
private def box36653_14_gram282_run8 : Option (Grid 11) := box36653_14_gram282_run8Rows.map Grid.ofRows
private theorem box36653_14_gram282_run8_eq : (box36653_14_gram282_run0.bind (run row36653Orientation.signs 2 0x40516120)) = box36653_14_gram282_run8 := by decide +kernel

private theorem box36653_14_gram282_run : box36653_14_gram281_left.bind (run row36653Orientation.signs 10 0x40516120a085a05264a8a685a285658282502150) = box36653_14_gram282_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x40516120a085a05264a8a685a285658282502150 box36653_14_gram282_run0_eq (box36653_14_gram282_run8_eq)

private def box36653_14_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram282_run8 0 0 0 8 (40397740279893) false).map Grid.toRows)
private def box36653_14_gram282_left : Option (Grid 11) := box36653_14_gram282_leftRows.map Grid.ofRows
private theorem box36653_14_gram282_left_eq : splitChild? row36653Orientation.signs box36653_14_gram282_run8 0 0 0 8 (40397740279893) false = box36653_14_gram282_left := by decide +kernel

private def box36653_14_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram282_run8 0 0 0 8 (40397740279893) true).map Grid.toRows)
private def box36653_14_gram282_right : Option (Grid 11) := box36653_14_gram282_rightRows.map Grid.ofRows
private theorem box36653_14_gram282_right_eq : splitChild? row36653Orientation.signs box36653_14_gram282_run8 0 0 0 8 (40397740279893) true = box36653_14_gram282_right := by decide +kernel

private def box36653_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram282_left.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184a083408164a0a680a38031808150))).map Grid.toRows)
private def box36653_14_gram283_run0 : Option (Grid 11) := box36653_14_gram283_run0Rows.map Grid.ofRows
private theorem box36653_14_gram283_run0_eq : (box36653_14_gram282_left.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184a083408164a0a680a38031808150)) = box36653_14_gram283_run0 := by decide +kernel

private def box36653_14_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram283_run0.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a4))).map Grid.toRows)
private def box36653_14_gram283_run8 : Option (Grid 11) := box36653_14_gram283_run8Rows.map Grid.ofRows
private theorem box36653_14_gram283_run8_eq : (box36653_14_gram283_run0.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a4)) = box36653_14_gram283_run8 := by decide +kernel

private theorem box36653_14_gram283_run : box36653_14_gram282_left.bind (run row36653Orientation.signs 16 0x603232616051632165206120321060a46184a083408164a0a680a38031808150) = box36653_14_gram283_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x603232616051632165206120321060a46184a083408164a0a680a38031808150 box36653_14_gram283_run0_eq (box36653_14_gram283_run8_eq)

def box36653_14_gram283 : Tree 11 := .close 16 0x603232616051632165206120321060a46184a083408164a0a680a38031808150
private theorem box36653_14_gram283_checked : box36653_14_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram282_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram283_run (by decide +kernel)

private def box36653_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram282_right.bind (run row36653Orientation.signs 8 0x6321612031203210216361a23162615260323261a1803210a68561846582318082508150))).map Grid.toRows)
private def box36653_14_gram284_run0 : Option (Grid 11) := box36653_14_gram284_run0Rows.map Grid.ofRows
private theorem box36653_14_gram284_run0_eq : (box36653_14_gram282_right.bind (run row36653Orientation.signs 8 0x6321612031203210216361a23162615260323261a1803210a68561846582318082508150)) = box36653_14_gram284_run0 := by decide +kernel

private def box36653_14_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram284_run0.bind (run row36653Orientation.signs 8 0x6321612031203210216361a23162615260323261))).map Grid.toRows)
private def box36653_14_gram284_run8 : Option (Grid 11) := box36653_14_gram284_run8Rows.map Grid.ofRows
private theorem box36653_14_gram284_run8_eq : (box36653_14_gram284_run0.bind (run row36653Orientation.signs 8 0x6321612031203210216361a23162615260323261)) = box36653_14_gram284_run8 := by decide +kernel

private def box36653_14_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram284_run8.bind (run row36653Orientation.signs 2 0x63216120))).map Grid.toRows)
private def box36653_14_gram284_run16 : Option (Grid 11) := box36653_14_gram284_run16Rows.map Grid.ofRows
private theorem box36653_14_gram284_run16_eq : (box36653_14_gram284_run8.bind (run row36653Orientation.signs 2 0x63216120)) = box36653_14_gram284_run16 := by decide +kernel

private theorem box36653_14_gram284_run : box36653_14_gram282_right.bind (run row36653Orientation.signs 18 0x6321612031203210216361a23162615260323261a1803210a68561846582318082508150) = box36653_14_gram284_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6321612031203210216361a23162615260323261a1803210a68561846582318082508150 box36653_14_gram284_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6321612031203210216361a23162615260323261 box36653_14_gram284_run8_eq (box36653_14_gram284_run16_eq))

def box36653_14_gram284 : Tree 11 := .close 18 0x6321612031203210216361a23162615260323261a1803210a68561846582318082508150
private theorem box36653_14_gram284_checked : box36653_14_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram282_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram284_run (by decide +kernel)

def box36653_14_gram282 : Tree 11 := .split 10 0x40516120a085a05264a8a685a285658282502150 0 8 (40397740279893) box36653_14_gram283 box36653_14_gram284
private theorem box36653_14_gram282_checked : box36653_14_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram282_run box36653_14_gram282_left_eq box36653_14_gram282_right_eq box36653_14_gram283_checked box36653_14_gram284_checked

private def box36653_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram281_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram285_run0 : Option (Grid 11) := box36653_14_gram285_run0Rows.map Grid.ofRows
private theorem box36653_14_gram285_run0_eq : (box36653_14_gram281_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram285_run0 := by decide +kernel

private theorem box36653_14_gram285_run : box36653_14_gram281_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram285_run0 :=
  box36653_14_gram285_run0_eq

private def box36653_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram285_run0 0 0 0 8 (40397740279893) false).map Grid.toRows)
private def box36653_14_gram285_left : Option (Grid 11) := box36653_14_gram285_leftRows.map Grid.ofRows
private theorem box36653_14_gram285_left_eq : splitChild? row36653Orientation.signs box36653_14_gram285_run0 0 0 0 8 (40397740279893) false = box36653_14_gram285_left := by decide +kernel

private def box36653_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram285_run0 0 0 0 8 (40397740279893) true).map Grid.toRows)
private def box36653_14_gram285_right : Option (Grid 11) := box36653_14_gram285_rightRows.map Grid.ofRows
private theorem box36653_14_gram285_right_eq : splitChild? row36653Orientation.signs box36653_14_gram285_run0 0 0 0 8 (40397740279893) true = box36653_14_gram285_right := by decide +kernel

private def box36653_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram285_left.bind (run row36653Orientation.signs 8 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8a685a285608365824081318082508150))).map Grid.toRows)
private def box36653_14_gram286_run0 : Option (Grid 11) := box36653_14_gram286_run0Rows.map Grid.ofRows
private theorem box36653_14_gram286_run0_eq : (box36653_14_gram285_left.bind (run row36653Orientation.signs 8 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8a685a285608365824081318082508150)) = box36653_14_gram286_run0 := by decide +kernel

private def box36653_14_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram286_run0.bind (run row36653Orientation.signs 8 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8))).map Grid.toRows)
private def box36653_14_gram286_run8 : Option (Grid 11) := box36653_14_gram286_run8Rows.map Grid.ofRows
private theorem box36653_14_gram286_run8_eq : (box36653_14_gram286_run0.bind (run row36653Orientation.signs 8 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8)) = box36653_14_gram286_run8 := by decide +kernel

private def box36653_14_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram286_run8.bind (run row36653Orientation.signs 8 0x613031206184816231626032326164a06120))).map Grid.toRows)
private def box36653_14_gram286_run16 : Option (Grid 11) := box36653_14_gram286_run16Rows.map Grid.ofRows
private theorem box36653_14_gram286_run16_eq : (box36653_14_gram286_run8.bind (run row36653Orientation.signs 8 0x613031206184816231626032326164a06120)) = box36653_14_gram286_run16 := by decide +kernel

private def box36653_14_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram286_run16.bind (run row36653Orientation.signs 1 0x6130))).map Grid.toRows)
private def box36653_14_gram286_run24 : Option (Grid 11) := box36653_14_gram286_run24Rows.map Grid.ofRows
private theorem box36653_14_gram286_run24_eq : (box36653_14_gram286_run16.bind (run row36653Orientation.signs 1 0x6130)) = box36653_14_gram286_run24 := by decide +kernel

private theorem box36653_14_gram286_run : box36653_14_gram285_left.bind (run row36653Orientation.signs 25 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8a685a285608365824081318082508150) = box36653_14_gram286_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8a685a285608365824081318082508150 box36653_14_gram286_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8 box36653_14_gram286_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x613031206184816231626032326164a06120 box36653_14_gram286_run16_eq (box36653_14_gram286_run24_eq)))

def box36653_14_gram286 : Tree 11 := .close 25 0x613031206184816231626032326164a06120a0856184a052605265325310321064a8a685a285608365824081318082508150
private theorem box36653_14_gram286_checked : box36653_14_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram285_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram286_run (by decide +kernel)

private def box36653_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram285_right.bind (run row36653Orientation.signs 6 0x548043804051531031808150))).map Grid.toRows)
private def box36653_14_gram287_run0 : Option (Grid 11) := box36653_14_gram287_run0Rows.map Grid.ofRows
private theorem box36653_14_gram287_run0_eq : (box36653_14_gram285_right.bind (run row36653Orientation.signs 6 0x548043804051531031808150)) = box36653_14_gram287_run0 := by decide +kernel

private theorem box36653_14_gram287_run : box36653_14_gram285_right.bind (run row36653Orientation.signs 6 0x548043804051531031808150) = box36653_14_gram287_run0 :=
  box36653_14_gram287_run0_eq

private def box36653_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram287_run0 0 0 5 8 (-114367572421611) false).map Grid.toRows)
private def box36653_14_gram287_left : Option (Grid 11) := box36653_14_gram287_leftRows.map Grid.ofRows
private theorem box36653_14_gram287_left_eq : splitChild? row36653Orientation.signs box36653_14_gram287_run0 0 0 5 8 (-114367572421611) false = box36653_14_gram287_left := by decide +kernel

private def box36653_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram287_run0 0 0 5 8 (-114367572421611) true).map Grid.toRows)
private def box36653_14_gram287_right : Option (Grid 11) := box36653_14_gram287_rightRows.map Grid.ofRows
private theorem box36653_14_gram287_right_eq : splitChild? row36653Orientation.signs box36653_14_gram287_run0 0 0 5 8 (-114367572421611) true = box36653_14_gram287_right := by decide +kernel

private def box36653_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram287_left.bind (run row36653Orientation.signs 8 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a2856184645365824051548053803280318082508150))).map Grid.toRows)
private def box36653_14_gram288_run0 : Option (Grid 11) := box36653_14_gram288_run0Rows.map Grid.ofRows
private theorem box36653_14_gram288_run0_eq : (box36653_14_gram287_left.bind (run row36653Orientation.signs 8 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a2856184645365824051548053803280318082508150)) = box36653_14_gram288_run0 := by decide +kernel

private def box36653_14_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram288_run0.bind (run row36653Orientation.signs 8 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a28561846453))).map Grid.toRows)
private def box36653_14_gram288_run8 : Option (Grid 11) := box36653_14_gram288_run8Rows.map Grid.ofRows
private theorem box36653_14_gram288_run8_eq : (box36653_14_gram288_run0.bind (run row36653Orientation.signs 8 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a28561846453)) = box36653_14_gram288_run8 := by decide +kernel

private def box36653_14_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram288_run8.bind (run row36653Orientation.signs 8 0xa261a621a680a1806120a085618464a28162a05260323261))).map Grid.toRows)
private def box36653_14_gram288_run16 : Option (Grid 11) := box36653_14_gram288_run16Rows.map Grid.ofRows
private theorem box36653_14_gram288_run16_eq : (box36653_14_gram288_run8.bind (run row36653Orientation.signs 8 0xa261a621a680a1806120a085618464a28162a05260323261)) = box36653_14_gram288_run16 := by decide +kernel

private def box36653_14_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram288_run16.bind (run row36653Orientation.signs 4 0xa261a621a680a180))).map Grid.toRows)
private def box36653_14_gram288_run24 : Option (Grid 11) := box36653_14_gram288_run24Rows.map Grid.ofRows
private theorem box36653_14_gram288_run24_eq : (box36653_14_gram288_run16.bind (run row36653Orientation.signs 4 0xa261a621a680a180)) = box36653_14_gram288_run24 := by decide +kernel

private theorem box36653_14_gram288_run : box36653_14_gram287_left.bind (run row36653Orientation.signs 28 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a2856184645365824051548053803280318082508150) = box36653_14_gram288_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a2856184645365824051548053803280318082508150 box36653_14_gram288_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a28561846453 box36653_14_gram288_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa261a621a680a1806120a085618464a28162a05260323261 box36653_14_gram288_run16_eq (box36653_14_gram288_run24_eq)))

def box36653_14_gram288 : Tree 11 := .close 28 0xa261a621a680a1806120a085618464a28162a052603232614251548061204286a685a2856184645365824051548053803280318082508150
private theorem box36653_14_gram288_checked : box36653_14_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram287_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram288_run (by decide +kernel)

private def box36653_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram287_right.bind (run row36653Orientation.signs 8 0x218681a561846453825361a2a16281626152326143806120a685a285a1856184645365824081538082508150))).map Grid.toRows)
private def box36653_14_gram289_run0 : Option (Grid 11) := box36653_14_gram289_run0Rows.map Grid.ofRows
private theorem box36653_14_gram289_run0_eq : (box36653_14_gram287_right.bind (run row36653Orientation.signs 8 0x218681a561846453825361a2a16281626152326143806120a685a285a1856184645365824081538082508150)) = box36653_14_gram289_run0 := by decide +kernel

private def box36653_14_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram289_run0.bind (run row36653Orientation.signs 8 0x218681a561846453825361a2a16281626152326143806120a685a285))).map Grid.toRows)
private def box36653_14_gram289_run8 : Option (Grid 11) := box36653_14_gram289_run8Rows.map Grid.ofRows
private theorem box36653_14_gram289_run8_eq : (box36653_14_gram289_run0.bind (run row36653Orientation.signs 8 0x218681a561846453825361a2a16281626152326143806120a685a285)) = box36653_14_gram289_run8 := by decide +kernel

private def box36653_14_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram289_run8.bind (run row36653Orientation.signs 6 0x218681a561846453825361a2))).map Grid.toRows)
private def box36653_14_gram289_run16 : Option (Grid 11) := box36653_14_gram289_run16Rows.map Grid.ofRows
private theorem box36653_14_gram289_run16_eq : (box36653_14_gram289_run8.bind (run row36653Orientation.signs 6 0x218681a561846453825361a2)) = box36653_14_gram289_run16 := by decide +kernel

private theorem box36653_14_gram289_run : box36653_14_gram287_right.bind (run row36653Orientation.signs 22 0x218681a561846453825361a2a16281626152326143806120a685a285a1856184645365824081538082508150) = box36653_14_gram289_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x218681a561846453825361a2a16281626152326143806120a685a285a1856184645365824081538082508150 box36653_14_gram289_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x218681a561846453825361a2a16281626152326143806120a685a285 box36653_14_gram289_run8_eq (box36653_14_gram289_run16_eq))

def box36653_14_gram289 : Tree 11 := .close 22 0x218681a561846453825361a2a16281626152326143806120a685a285a1856184645365824081538082508150
private theorem box36653_14_gram289_checked : box36653_14_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram287_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram289_run (by decide +kernel)

def box36653_14_gram287 : Tree 11 := .split 6 0x548043804051531031808150 5 8 (-114367572421611) box36653_14_gram288 box36653_14_gram289
private theorem box36653_14_gram287_checked : box36653_14_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram285_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram287_run box36653_14_gram287_left_eq box36653_14_gram287_right_eq box36653_14_gram288_checked box36653_14_gram289_checked

def box36653_14_gram285 : Tree 11 := .split 1 0x2150 0 8 (40397740279893) box36653_14_gram286 box36653_14_gram287
private theorem box36653_14_gram285_checked : box36653_14_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram285_run box36653_14_gram285_left_eq box36653_14_gram285_right_eq box36653_14_gram286_checked box36653_14_gram287_checked

def box36653_14_gram281 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram282 box36653_14_gram285
private theorem box36653_14_gram281_checked : box36653_14_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram271_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram281_run box36653_14_gram281_left_eq box36653_14_gram281_right_eq box36653_14_gram282_checked box36653_14_gram285_checked

def box36653_14_gram271 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram272 box36653_14_gram281
private theorem box36653_14_gram271_checked : box36653_14_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram265_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram271_run box36653_14_gram271_left_eq box36653_14_gram271_right_eq box36653_14_gram272_checked box36653_14_gram281_checked

def box36653_14_gram265 : Tree 11 := .split 1 0x2150 0 8 (28069434922940) box36653_14_gram266 box36653_14_gram271
private theorem box36653_14_gram265_checked : box36653_14_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram251_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram265_run box36653_14_gram265_left_eq box36653_14_gram265_right_eq box36653_14_gram266_checked box36653_14_gram271_checked

def box36653_14_gram251 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram252 box36653_14_gram265
private theorem box36653_14_gram251_checked : box36653_14_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram245_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram251_run box36653_14_gram251_left_eq box36653_14_gram251_right_eq box36653_14_gram252_checked box36653_14_gram265_checked

def box36653_14_gram245 : Tree 11 := .split 1 0xa083 5 8 (-151352488492470) box36653_14_gram246 box36653_14_gram251
theorem box36653_14_gram245_checked : box36653_14_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram244_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram245_run box36653_14_gram245_left_eq box36653_14_gram245_right_eq box36653_14_gram246_checked box36653_14_gram251_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
