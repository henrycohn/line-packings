module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram212_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram213_run0 : Option (Grid 11) := box36653_11_gram213_run0Rows.map Grid.ofRows
private theorem box36653_11_gram213_run0_eq : (box36653_11_gram212_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram213_run0 := by decide +kernel

private theorem box36653_11_gram213_run : box36653_11_gram212_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram213_run0 :=
  box36653_11_gram213_run0_eq

private def box36653_11_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram213_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram213_left : Option (Grid 11) := box36653_11_gram213_leftRows.map Grid.ofRows
private theorem box36653_11_gram213_left_eq : splitChild? row36653Orientation.signs box36653_11_gram213_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram213_left := by decide +kernel

private def box36653_11_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram213_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram213_right : Option (Grid 11) := box36653_11_gram213_rightRows.map Grid.ofRows
private theorem box36653_11_gram213_right_eq : splitChild? row36653Orientation.signs box36653_11_gram213_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram213_right := by decide +kernel

private def box36653_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram213_left.bind (run row36653Orientation.signs 6 0xa2856052405165a854a882a5))).map Grid.toRows)
private def box36653_11_gram214_run0 : Option (Grid 11) := box36653_11_gram214_run0Rows.map Grid.ofRows
private theorem box36653_11_gram214_run0_eq : (box36653_11_gram213_left.bind (run row36653Orientation.signs 6 0xa2856052405165a854a882a5)) = box36653_11_gram214_run0 := by decide +kernel

private theorem box36653_11_gram214_run : box36653_11_gram213_left.bind (run row36653Orientation.signs 6 0xa2856052405165a854a882a5) = box36653_11_gram214_run0 :=
  box36653_11_gram214_run0_eq

private def box36653_11_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram214_run0 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram214_left : Option (Grid 11) := box36653_11_gram214_leftRows.map Grid.ofRows
private theorem box36653_11_gram214_left_eq : splitChild? row36653Orientation.signs box36653_11_gram214_run0 0 0 0 5 (174423483979417) false = box36653_11_gram214_left := by decide +kernel

private def box36653_11_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram214_run0 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram214_right : Option (Grid 11) := box36653_11_gram214_rightRows.map Grid.ofRows
private theorem box36653_11_gram214_right_eq : splitChild? row36653Orientation.signs box36653_11_gram214_run0 0 0 0 5 (174423483979417) true = box36653_11_gram214_right := by decide +kernel

private def box36653_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram214_left.bind (run row36653Orientation.signs 8 0x8064405164806450541040868063605264a063806520a68560526520a0526052))).map Grid.toRows)
private def box36653_11_gram215_run0 : Option (Grid 11) := box36653_11_gram215_run0Rows.map Grid.ofRows
private theorem box36653_11_gram215_run0_eq : (box36653_11_gram214_left.bind (run row36653Orientation.signs 8 0x8064405164806450541040868063605264a063806520a68560526520a0526052)) = box36653_11_gram215_run0 := by decide +kernel

private def box36653_11_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram215_run0.bind (run row36653Orientation.signs 8 0x80644051648064505410408680636052))).map Grid.toRows)
private def box36653_11_gram215_run8 : Option (Grid 11) := box36653_11_gram215_run8Rows.map Grid.ofRows
private theorem box36653_11_gram215_run8_eq : (box36653_11_gram215_run0.bind (run row36653Orientation.signs 8 0x80644051648064505410408680636052)) = box36653_11_gram215_run8 := by decide +kernel

private theorem box36653_11_gram215_run : box36653_11_gram214_left.bind (run row36653Orientation.signs 16 0x8064405164806450541040868063605264a063806520a68560526520a0526052) = box36653_11_gram215_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8064405164806450541040868063605264a063806520a68560526520a0526052 box36653_11_gram215_run0_eq (box36653_11_gram215_run8_eq)

def box36653_11_gram215 : Tree 11 := .close 16 0x8064405164806450541040868063605264a063806520a68560526520a0526052
private theorem box36653_11_gram215_checked : box36653_11_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram214_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram215_run (by decide +kernel)

private def box36653_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram214_right.bind (run row36653Orientation.signs 8 0x806440516480645054104086605264a8a685652060526520))).map Grid.toRows)
private def box36653_11_gram216_run0 : Option (Grid 11) := box36653_11_gram216_run0Rows.map Grid.ofRows
private theorem box36653_11_gram216_run0_eq : (box36653_11_gram214_right.bind (run row36653Orientation.signs 8 0x806440516480645054104086605264a8a685652060526520)) = box36653_11_gram216_run0 := by decide +kernel

private def box36653_11_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram216_run0.bind (run row36653Orientation.signs 4 0x8064405164806450))).map Grid.toRows)
private def box36653_11_gram216_run8 : Option (Grid 11) := box36653_11_gram216_run8Rows.map Grid.ofRows
private theorem box36653_11_gram216_run8_eq : (box36653_11_gram216_run0.bind (run row36653Orientation.signs 4 0x8064405164806450)) = box36653_11_gram216_run8 := by decide +kernel

private theorem box36653_11_gram216_run : box36653_11_gram214_right.bind (run row36653Orientation.signs 12 0x806440516480645054104086605264a8a685652060526520) = box36653_11_gram216_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x806440516480645054104086605264a8a685652060526520 box36653_11_gram216_run0_eq (box36653_11_gram216_run8_eq)

def box36653_11_gram216 : Tree 11 := .close 12 0x806440516480645054104086605264a8a685652060526520
private theorem box36653_11_gram216_checked : box36653_11_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram214_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram216_run (by decide +kernel)

def box36653_11_gram214 : Tree 11 := .split 6 0xa2856052405165a854a882a5 0 5 (174423483979417) box36653_11_gram215 box36653_11_gram216
private theorem box36653_11_gram214_checked : box36653_11_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram213_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram214_run box36653_11_gram214_left_eq box36653_11_gram214_right_eq box36653_11_gram215_checked box36653_11_gram216_checked

private theorem box36653_11_gram217_run : box36653_11_gram213_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram213_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram213_right

private def box36653_11_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram213_right 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram217_left : Option (Grid 11) := box36653_11_gram217_leftRows.map Grid.ofRows
private theorem box36653_11_gram217_left_eq : splitChild? row36653Orientation.signs box36653_11_gram213_right 0 0 0 5 (174423483979417) false = box36653_11_gram217_left := by decide +kernel

private def box36653_11_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram213_right 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram217_right : Option (Grid 11) := box36653_11_gram217_rightRows.map Grid.ofRows
private theorem box36653_11_gram217_right_eq : splitChild? row36653Orientation.signs box36653_11_gram213_right 0 0 0 5 (174423483979417) true = box36653_11_gram217_right := by decide +kernel

private def box36653_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram217_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram218_run0 : Option (Grid 11) := box36653_11_gram218_run0Rows.map Grid.ofRows
private theorem box36653_11_gram218_run0_eq : (box36653_11_gram217_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram218_run0 := by decide +kernel

private theorem box36653_11_gram218_run : box36653_11_gram217_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram218_run0 :=
  box36653_11_gram218_run0_eq

private def box36653_11_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram218_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram218_left : Option (Grid 11) := box36653_11_gram218_leftRows.map Grid.ofRows
private theorem box36653_11_gram218_left_eq : splitChild? row36653Orientation.signs box36653_11_gram218_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram218_left := by decide +kernel

private def box36653_11_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram218_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram218_right : Option (Grid 11) := box36653_11_gram218_rightRows.map Grid.ofRows
private theorem box36653_11_gram218_right_eq : splitChild? row36653Orientation.signs box36653_11_gram218_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram218_right := by decide +kernel

private def box36653_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram218_left.bind (run row36653Orientation.signs 8 0xa68560526520a052605265a854a8a285))).map Grid.toRows)
private def box36653_11_gram219_run0 : Option (Grid 11) := box36653_11_gram219_run0Rows.map Grid.ofRows
private theorem box36653_11_gram219_run0_eq : (box36653_11_gram218_left.bind (run row36653Orientation.signs 8 0xa68560526520a052605265a854a8a285)) = box36653_11_gram219_run0 := by decide +kernel

private theorem box36653_11_gram219_run : box36653_11_gram218_left.bind (run row36653Orientation.signs 8 0xa68560526520a052605265a854a8a285) = box36653_11_gram219_run0 :=
  box36653_11_gram219_run0_eq

private def box36653_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram219_run0 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram219_left : Option (Grid 11) := box36653_11_gram219_leftRows.map Grid.ofRows
private theorem box36653_11_gram219_left_eq : splitChild? row36653Orientation.signs box36653_11_gram219_run0 0 0 0 8 (24707699522148) false = box36653_11_gram219_left := by decide +kernel

private def box36653_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram219_run0 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram219_right : Option (Grid 11) := box36653_11_gram219_rightRows.map Grid.ofRows
private theorem box36653_11_gram219_right_eq : splitChild? row36653Orientation.signs box36653_11_gram219_run0 0 0 0 8 (24707699522148) true = box36653_11_gram219_right := by decide +kernel

private def box36653_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram219_left.bind (run row36653Orientation.signs 8 0x108681a5a1656184a16481646052a680648064506520612040a6a685a085a0656184a0836083658282508150))).map Grid.toRows)
private def box36653_11_gram220_run0 : Option (Grid 11) := box36653_11_gram220_run0Rows.map Grid.ofRows
private theorem box36653_11_gram220_run0_eq : (box36653_11_gram219_left.bind (run row36653Orientation.signs 8 0x108681a5a1656184a16481646052a680648064506520612040a6a685a085a0656184a0836083658282508150)) = box36653_11_gram220_run0 := by decide +kernel

private def box36653_11_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram220_run0.bind (run row36653Orientation.signs 8 0x108681a5a1656184a16481646052a680648064506520612040a6a685))).map Grid.toRows)
private def box36653_11_gram220_run8 : Option (Grid 11) := box36653_11_gram220_run8Rows.map Grid.ofRows
private theorem box36653_11_gram220_run8_eq : (box36653_11_gram220_run0.bind (run row36653Orientation.signs 8 0x108681a5a1656184a16481646052a680648064506520612040a6a685)) = box36653_11_gram220_run8 := by decide +kernel

private def box36653_11_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram220_run8.bind (run row36653Orientation.signs 6 0x108681a5a1656184a1648164))).map Grid.toRows)
private def box36653_11_gram220_run16 : Option (Grid 11) := box36653_11_gram220_run16Rows.map Grid.ofRows
private theorem box36653_11_gram220_run16_eq : (box36653_11_gram220_run8.bind (run row36653Orientation.signs 6 0x108681a5a1656184a1648164)) = box36653_11_gram220_run16 := by decide +kernel

private theorem box36653_11_gram220_run : box36653_11_gram219_left.bind (run row36653Orientation.signs 22 0x108681a5a1656184a16481646052a680648064506520612040a6a685a085a0656184a0836083658282508150) = box36653_11_gram220_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x108681a5a1656184a16481646052a680648064506520612040a6a685a085a0656184a0836083658282508150 box36653_11_gram220_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x108681a5a1656184a16481646052a680648064506520612040a6a685 box36653_11_gram220_run8_eq (box36653_11_gram220_run16_eq))

def box36653_11_gram220 : Tree 11 := .close 22 0x108681a5a1656184a16481646052a680648064506520612040a6a685a085a0656184a0836083658282508150
private theorem box36653_11_gram220_checked : box36653_11_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram219_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram220_run (by decide +kernel)

private theorem box36653_11_gram221_run : box36653_11_gram219_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram219_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram219_right

private def box36653_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram219_right 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram221_left : Option (Grid 11) := box36653_11_gram221_leftRows.map Grid.ofRows
private theorem box36653_11_gram221_left_eq : splitChild? row36653Orientation.signs box36653_11_gram219_right 0 0 0 5 (161947168607978) false = box36653_11_gram221_left := by decide +kernel

private def box36653_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram219_right 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram221_right : Option (Grid 11) := box36653_11_gram221_rightRows.map Grid.ofRows
private theorem box36653_11_gram221_right_eq : splitChild? row36653Orientation.signs box36653_11_gram219_right 0 0 0 5 (161947168607978) true = box36653_11_gram221_right := by decide +kernel

private def box36653_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram221_left.bind (run row36653Orientation.signs 8 0x80a5a083a360a386a685a085a0656582a0528250))).map Grid.toRows)
private def box36653_11_gram222_run0 : Option (Grid 11) := box36653_11_gram222_run0Rows.map Grid.ofRows
private theorem box36653_11_gram222_run0_eq : (box36653_11_gram221_left.bind (run row36653Orientation.signs 8 0x80a5a083a360a386a685a085a0656582a0528250)) = box36653_11_gram222_run0 := by decide +kernel

private def box36653_11_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram222_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_11_gram222_run8 : Option (Grid 11) := box36653_11_gram222_run8Rows.map Grid.ofRows
private theorem box36653_11_gram222_run8_eq : (box36653_11_gram222_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_11_gram222_run8 := by decide +kernel

private theorem box36653_11_gram222_run : box36653_11_gram221_left.bind (run row36653Orientation.signs 10 0x80a5a083a360a386a685a085a0656582a0528250) = box36653_11_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a360a386a685a085a0656582a0528250 box36653_11_gram222_run0_eq (box36653_11_gram222_run8_eq)

def box36653_11_gram222 : Tree 11 := .close 10 0x80a5a083a360a386a685a085a0656582a0528250
private theorem box36653_11_gram222_checked : box36653_11_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram222_run (by decide +kernel)

private def box36653_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram221_right.bind (run row36653Orientation.signs 8 0x8032826132616180316061846052613265806120321064a8a68565823180825081502150))).map Grid.toRows)
private def box36653_11_gram223_run0 : Option (Grid 11) := box36653_11_gram223_run0Rows.map Grid.ofRows
private theorem box36653_11_gram223_run0_eq : (box36653_11_gram221_right.bind (run row36653Orientation.signs 8 0x8032826132616180316061846052613265806120321064a8a68565823180825081502150)) = box36653_11_gram223_run0 := by decide +kernel

private def box36653_11_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram223_run0.bind (run row36653Orientation.signs 8 0x8032826132616180316061846052613265806120))).map Grid.toRows)
private def box36653_11_gram223_run8 : Option (Grid 11) := box36653_11_gram223_run8Rows.map Grid.ofRows
private theorem box36653_11_gram223_run8_eq : (box36653_11_gram223_run0.bind (run row36653Orientation.signs 8 0x8032826132616180316061846052613265806120)) = box36653_11_gram223_run8 := by decide +kernel

private def box36653_11_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram223_run8.bind (run row36653Orientation.signs 2 0x80328261))).map Grid.toRows)
private def box36653_11_gram223_run16 : Option (Grid 11) := box36653_11_gram223_run16Rows.map Grid.ofRows
private theorem box36653_11_gram223_run16_eq : (box36653_11_gram223_run8.bind (run row36653Orientation.signs 2 0x80328261)) = box36653_11_gram223_run16 := by decide +kernel

private theorem box36653_11_gram223_run : box36653_11_gram221_right.bind (run row36653Orientation.signs 18 0x8032826132616180316061846052613265806120321064a8a68565823180825081502150) = box36653_11_gram223_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8032826132616180316061846052613265806120321064a8a68565823180825081502150 box36653_11_gram223_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8032826132616180316061846052613265806120 box36653_11_gram223_run8_eq (box36653_11_gram223_run16_eq))

def box36653_11_gram223 : Tree 11 := .close 18 0x8032826132616180316061846052613265806120321064a8a68565823180825081502150
private theorem box36653_11_gram223_checked : box36653_11_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram223_run (by decide +kernel)

def box36653_11_gram221 : Tree 11 := .split 0 0x0 0 5 (161947168607978) box36653_11_gram222 box36653_11_gram223
private theorem box36653_11_gram221_checked : box36653_11_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram219_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram221_run box36653_11_gram221_left_eq box36653_11_gram221_right_eq box36653_11_gram222_checked box36653_11_gram223_checked

def box36653_11_gram219 : Tree 11 := .split 8 0xa68560526520a052605265a854a8a285 0 8 (24707699522148) box36653_11_gram220 box36653_11_gram221
private theorem box36653_11_gram219_checked : box36653_11_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram218_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram219_run box36653_11_gram219_left_eq box36653_11_gram219_right_eq box36653_11_gram220_checked box36653_11_gram221_checked

private def box36653_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram218_right.bind (run row36653Orientation.signs 8 0xa085a0525310a685a2856582318082508150))).map Grid.toRows)
private def box36653_11_gram224_run0 : Option (Grid 11) := box36653_11_gram224_run0Rows.map Grid.ofRows
private theorem box36653_11_gram224_run0_eq : (box36653_11_gram218_right.bind (run row36653Orientation.signs 8 0xa085a0525310a685a2856582318082508150)) = box36653_11_gram224_run0 := by decide +kernel

private def box36653_11_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram224_run0.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_11_gram224_run8 : Option (Grid 11) := box36653_11_gram224_run8Rows.map Grid.ofRows
private theorem box36653_11_gram224_run8_eq : (box36653_11_gram224_run0.bind (run row36653Orientation.signs 1 0xa085)) = box36653_11_gram224_run8 := by decide +kernel

private theorem box36653_11_gram224_run : box36653_11_gram218_right.bind (run row36653Orientation.signs 9 0xa085a0525310a685a2856582318082508150) = box36653_11_gram224_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa085a0525310a685a2856582318082508150 box36653_11_gram224_run0_eq (box36653_11_gram224_run8_eq)

private def box36653_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram224_run8 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram224_left : Option (Grid 11) := box36653_11_gram224_leftRows.map Grid.ofRows
private theorem box36653_11_gram224_left_eq : splitChild? row36653Orientation.signs box36653_11_gram224_run8 0 0 0 8 (24707699522148) false = box36653_11_gram224_left := by decide +kernel

private def box36653_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram224_run8 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram224_right : Option (Grid 11) := box36653_11_gram224_rightRows.map Grid.ofRows
private theorem box36653_11_gram224_right_eq : splitChild? row36653Orientation.signs box36653_11_gram224_run8 0 0 0 8 (24707699522148) true = box36653_11_gram224_right := by decide +kernel

private def box36653_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram224_left.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085a36560836582a6805380318082508150))).map Grid.toRows)
private def box36653_11_gram225_run0 : Option (Grid 11) := box36653_11_gram225_run0Rows.map Grid.ofRows
private theorem box36653_11_gram225_run0_eq : (box36653_11_gram224_left.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085a36560836582a6805380318082508150)) = box36653_11_gram225_run0 := by decide +kernel

private def box36653_11_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram225_run0.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085))).map Grid.toRows)
private def box36653_11_gram225_run8 : Option (Grid 11) := box36653_11_gram225_run8Rows.map Grid.ofRows
private theorem box36653_11_gram225_run8_eq : (box36653_11_gram225_run0.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085)) = box36653_11_gram225_run8 := by decide +kernel

private def box36653_11_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram225_run8.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1))).map Grid.toRows)
private def box36653_11_gram225_run16 : Option (Grid 11) := box36653_11_gram225_run16Rows.map Grid.ofRows
private theorem box36653_11_gram225_run16_eq : (box36653_11_gram225_run8.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1)) = box36653_11_gram225_run16 := by decide +kernel

private def box36653_11_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram225_run16.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286))).map Grid.toRows)
private def box36653_11_gram225_run24 : Option (Grid 11) := box36653_11_gram225_run24Rows.map Grid.ofRows
private theorem box36653_11_gram225_run24_eq : (box36653_11_gram225_run16.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286)) = box36653_11_gram225_run24 := by decide +kernel

private def box36653_11_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram225_run24.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1))).map Grid.toRows)
private def box36653_11_gram225_run32 : Option (Grid 11) := box36653_11_gram225_run32Rows.map Grid.ofRows
private theorem box36653_11_gram225_run32_eq : (box36653_11_gram225_run24.bind (run row36653Orientation.signs 8 0x421021a642864086a16561a46084a26440626052653264a142a1)) = box36653_11_gram225_run32 := by decide +kernel

private def box36653_11_gram225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram225_run32.bind (run row36653Orientation.signs 5 0x421021a642864086a165))).map Grid.toRows)
private def box36653_11_gram225_run40 : Option (Grid 11) := box36653_11_gram225_run40Rows.map Grid.ofRows
private theorem box36653_11_gram225_run40_eq : (box36653_11_gram225_run32.bind (run row36653Orientation.signs 5 0x421021a642864086a165)) = box36653_11_gram225_run40 := by decide +kernel

private theorem box36653_11_gram225_run : box36653_11_gram224_left.bind (run row36653Orientation.signs 45 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085a36560836582a6805380318082508150) = box36653_11_gram225_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085a36560836582a6805380318082508150 box36653_11_gram225_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085 box36653_11_gram225_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1 box36653_11_gram225_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286 box36653_11_gram225_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x421021a642864086a16561a46084a26440626052653264a142a1 box36653_11_gram225_run32_eq (box36653_11_gram225_run40_eq)))))

def box36653_11_gram225 : Tree 11 := .close 45 0x421021a642864086a16561a46084a26440626052653264a142a1425160514051a68053a854a642a64286a685a365a165618460526532613254a1a680a1806120321064a853a8a285a085a36560836582a6805380318082508150
private theorem box36653_11_gram225_checked : box36653_11_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram224_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram225_run (by decide +kernel)

private def box36653_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram224_right.bind (run row36653Orientation.signs 8 0x612060a4a08353a8a3656052a6805310a085a08365825380318082508150))).map Grid.toRows)
private def box36653_11_gram226_run0 : Option (Grid 11) := box36653_11_gram226_run0Rows.map Grid.ofRows
private theorem box36653_11_gram226_run0_eq : (box36653_11_gram224_right.bind (run row36653Orientation.signs 8 0x612060a4a08353a8a3656052a6805310a085a08365825380318082508150)) = box36653_11_gram226_run0 := by decide +kernel

private def box36653_11_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram226_run0.bind (run row36653Orientation.signs 7 0x612060a4a08353a8a3656052a680))).map Grid.toRows)
private def box36653_11_gram226_run8 : Option (Grid 11) := box36653_11_gram226_run8Rows.map Grid.ofRows
private theorem box36653_11_gram226_run8_eq : (box36653_11_gram226_run0.bind (run row36653Orientation.signs 7 0x612060a4a08353a8a3656052a680)) = box36653_11_gram226_run8 := by decide +kernel

private theorem box36653_11_gram226_run : box36653_11_gram224_right.bind (run row36653Orientation.signs 15 0x612060a4a08353a8a3656052a6805310a085a08365825380318082508150) = box36653_11_gram226_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x612060a4a08353a8a3656052a6805310a085a08365825380318082508150 box36653_11_gram226_run0_eq (box36653_11_gram226_run8_eq)

private def box36653_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram226_run8 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram226_left : Option (Grid 11) := box36653_11_gram226_leftRows.map Grid.ofRows
private theorem box36653_11_gram226_left_eq : splitChild? row36653Orientation.signs box36653_11_gram226_run8 0 0 5 8 (-112041907122223) false = box36653_11_gram226_left := by decide +kernel

private def box36653_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram226_run8 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram226_right : Option (Grid 11) := box36653_11_gram226_rightRows.map Grid.ofRows
private theorem box36653_11_gram226_right_eq : splitChild? row36653Orientation.signs box36653_11_gram226_run8 0 0 5 8 (-112041907122223) true = box36653_11_gram226_right := by decide +kernel

private def box36653_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram226_left.bind (run row36653Orientation.signs 8 0x6052605165206120651060a4618460a264a0a680a08360a2a360a685a285a085a365658282508150))).map Grid.toRows)
private def box36653_11_gram227_run0 : Option (Grid 11) := box36653_11_gram227_run0Rows.map Grid.ofRows
private theorem box36653_11_gram227_run0_eq : (box36653_11_gram226_left.bind (run row36653Orientation.signs 8 0x6052605165206120651060a4618460a264a0a680a08360a2a360a685a285a085a365658282508150)) = box36653_11_gram227_run0 := by decide +kernel

private def box36653_11_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram227_run0.bind (run row36653Orientation.signs 8 0x6052605165206120651060a4618460a264a0a680a08360a2))).map Grid.toRows)
private def box36653_11_gram227_run8 : Option (Grid 11) := box36653_11_gram227_run8Rows.map Grid.ofRows
private theorem box36653_11_gram227_run8_eq : (box36653_11_gram227_run0.bind (run row36653Orientation.signs 8 0x6052605165206120651060a4618460a264a0a680a08360a2)) = box36653_11_gram227_run8 := by decide +kernel

private def box36653_11_gram227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram227_run8.bind (run row36653Orientation.signs 4 0x6052605165206120))).map Grid.toRows)
private def box36653_11_gram227_run16 : Option (Grid 11) := box36653_11_gram227_run16Rows.map Grid.ofRows
private theorem box36653_11_gram227_run16_eq : (box36653_11_gram227_run8.bind (run row36653Orientation.signs 4 0x6052605165206120)) = box36653_11_gram227_run16 := by decide +kernel

private theorem box36653_11_gram227_run : box36653_11_gram226_left.bind (run row36653Orientation.signs 20 0x6052605165206120651060a4618460a264a0a680a08360a2a360a685a285a085a365658282508150) = box36653_11_gram227_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x6052605165206120651060a4618460a264a0a680a08360a2a360a685a285a085a365658282508150 box36653_11_gram227_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x6052605165206120651060a4618460a264a0a680a08360a2 box36653_11_gram227_run8_eq (box36653_11_gram227_run16_eq))

def box36653_11_gram227 : Tree 11 := .close 20 0x6052605165206120651060a4618460a264a0a680a08360a2a360a685a285a085a365658282508150
private theorem box36653_11_gram227_checked : box36653_11_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram227_run (by decide +kernel)

private def box36653_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram226_right.bind (run row36653Orientation.signs 8 0xa41040a6a6856085a1656184a083645365326132a680a1803250321053a8a385a085a3655380))).map Grid.toRows)
private def box36653_11_gram228_run0 : Option (Grid 11) := box36653_11_gram228_run0Rows.map Grid.ofRows
private theorem box36653_11_gram228_run0_eq : (box36653_11_gram226_right.bind (run row36653Orientation.signs 8 0xa41040a6a6856085a1656184a083645365326132a680a1803250321053a8a385a085a3655380)) = box36653_11_gram228_run0 := by decide +kernel

private def box36653_11_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram228_run0.bind (run row36653Orientation.signs 8 0xa41040a6a6856085a1656184a083645365326132a680))).map Grid.toRows)
private def box36653_11_gram228_run8 : Option (Grid 11) := box36653_11_gram228_run8Rows.map Grid.ofRows
private theorem box36653_11_gram228_run8_eq : (box36653_11_gram228_run0.bind (run row36653Orientation.signs 8 0xa41040a6a6856085a1656184a083645365326132a680)) = box36653_11_gram228_run8 := by decide +kernel

private def box36653_11_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram228_run8.bind (run row36653Orientation.signs 3 0xa41040a6a685))).map Grid.toRows)
private def box36653_11_gram228_run16 : Option (Grid 11) := box36653_11_gram228_run16Rows.map Grid.ofRows
private theorem box36653_11_gram228_run16_eq : (box36653_11_gram228_run8.bind (run row36653Orientation.signs 3 0xa41040a6a685)) = box36653_11_gram228_run16 := by decide +kernel

private theorem box36653_11_gram228_run : box36653_11_gram226_right.bind (run row36653Orientation.signs 19 0xa41040a6a6856085a1656184a083645365326132a680a1803250321053a8a385a085a3655380) = box36653_11_gram228_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa41040a6a6856085a1656184a083645365326132a680a1803250321053a8a385a085a3655380 box36653_11_gram228_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa41040a6a6856085a1656184a083645365326132a680 box36653_11_gram228_run8_eq (box36653_11_gram228_run16_eq))

def box36653_11_gram228 : Tree 11 := .close 19 0xa41040a6a6856085a1656184a083645365326132a680a1803250321053a8a385a085a3655380
private theorem box36653_11_gram228_checked : box36653_11_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram228_run (by decide +kernel)

def box36653_11_gram226 : Tree 11 := .split 15 0x612060a4a08353a8a3656052a6805310a085a08365825380318082508150 5 8 (-112041907122223) box36653_11_gram227 box36653_11_gram228
private theorem box36653_11_gram226_checked : box36653_11_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram226_run box36653_11_gram226_left_eq box36653_11_gram226_right_eq box36653_11_gram227_checked box36653_11_gram228_checked

def box36653_11_gram224 : Tree 11 := .split 9 0xa085a0525310a685a2856582318082508150 0 8 (24707699522148) box36653_11_gram225 box36653_11_gram226
private theorem box36653_11_gram224_checked : box36653_11_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram218_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram224_run box36653_11_gram224_left_eq box36653_11_gram224_right_eq box36653_11_gram225_checked box36653_11_gram226_checked

def box36653_11_gram218 : Tree 11 := .split 1 0x2150 5 8 (-124518222493662) box36653_11_gram219 box36653_11_gram224
private theorem box36653_11_gram218_checked : box36653_11_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram217_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram218_run box36653_11_gram218_left_eq box36653_11_gram218_right_eq box36653_11_gram219_checked box36653_11_gram224_checked

private def box36653_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram217_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram229_run0 : Option (Grid 11) := box36653_11_gram229_run0Rows.map Grid.ofRows
private theorem box36653_11_gram229_run0_eq : (box36653_11_gram217_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram229_run0 := by decide +kernel

private theorem box36653_11_gram229_run : box36653_11_gram217_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram229_run0 :=
  box36653_11_gram229_run0_eq

private def box36653_11_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram229_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram229_left : Option (Grid 11) := box36653_11_gram229_leftRows.map Grid.ofRows
private theorem box36653_11_gram229_left_eq : splitChild? row36653Orientation.signs box36653_11_gram229_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram229_left := by decide +kernel

private def box36653_11_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram229_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram229_right : Option (Grid 11) := box36653_11_gram229_rightRows.map Grid.ofRows
private theorem box36653_11_gram229_right_eq : splitChild? row36653Orientation.signs box36653_11_gram229_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram229_right := by decide +kernel

private def box36653_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram229_left.bind (run row36653Orientation.signs 2 0x65a8a285))).map Grid.toRows)
private def box36653_11_gram230_run0 : Option (Grid 11) := box36653_11_gram230_run0Rows.map Grid.ofRows
private theorem box36653_11_gram230_run0_eq : (box36653_11_gram229_left.bind (run row36653Orientation.signs 2 0x65a8a285)) = box36653_11_gram230_run0 := by decide +kernel

private theorem box36653_11_gram230_run : box36653_11_gram229_left.bind (run row36653Orientation.signs 2 0x65a8a285) = box36653_11_gram230_run0 :=
  box36653_11_gram230_run0_eq

private def box36653_11_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram230_run0 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram230_left : Option (Grid 11) := box36653_11_gram230_leftRows.map Grid.ofRows
private theorem box36653_11_gram230_left_eq : splitChild? row36653Orientation.signs box36653_11_gram230_run0 0 0 0 8 (24707699522148) false = box36653_11_gram230_left := by decide +kernel

private def box36653_11_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram230_run0 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram230_right : Option (Grid 11) := box36653_11_gram230_rightRows.map Grid.ofRows
private theorem box36653_11_gram230_right_eq : splitChild? row36653Orientation.signs box36653_11_gram230_run0 0 0 0 8 (24707699522148) true = box36653_11_gram230_right := by decide +kernel

private def box36653_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram230_left.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0526052652060836052))).map Grid.toRows)
private def box36653_11_gram231_run0 : Option (Grid 11) := box36653_11_gram231_run0Rows.map Grid.ofRows
private theorem box36653_11_gram231_run0_eq : (box36653_11_gram230_left.bind (run row36653Orientation.signs 8 0x504154a640a6a685a0526052652060836052)) = box36653_11_gram231_run0 := by decide +kernel

private def box36653_11_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram231_run0.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_11_gram231_run8 : Option (Grid 11) := box36653_11_gram231_run8Rows.map Grid.ofRows
private theorem box36653_11_gram231_run8_eq : (box36653_11_gram231_run0.bind (run row36653Orientation.signs 1 0x5041)) = box36653_11_gram231_run8 := by decide +kernel

private theorem box36653_11_gram231_run : box36653_11_gram230_left.bind (run row36653Orientation.signs 9 0x504154a640a6a685a0526052652060836052) = box36653_11_gram231_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x504154a640a6a685a0526052652060836052 box36653_11_gram231_run0_eq (box36653_11_gram231_run8_eq)

def box36653_11_gram231 : Tree 11 := .close 9 0x504154a640a6a685a0526052652060836052
private theorem box36653_11_gram231_checked : box36653_11_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram231_run (by decide +kernel)

private def box36653_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram230_right.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_11_gram232_run0 : Option (Grid 11) := box36653_11_gram232_run0Rows.map Grid.ofRows
private theorem box36653_11_gram232_run0_eq : (box36653_11_gram230_right.bind (run row36653Orientation.signs 1 0x6052)) = box36653_11_gram232_run0 := by decide +kernel

private theorem box36653_11_gram232_run : box36653_11_gram230_right.bind (run row36653Orientation.signs 1 0x6052) = box36653_11_gram232_run0 :=
  box36653_11_gram232_run0_eq

private def box36653_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram232_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram232_left : Option (Grid 11) := box36653_11_gram232_leftRows.map Grid.ofRows
private theorem box36653_11_gram232_left_eq : splitChild? row36653Orientation.signs box36653_11_gram232_run0 0 0 0 5 (186899799350856) false = box36653_11_gram232_left := by decide +kernel

private def box36653_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram232_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram232_right : Option (Grid 11) := box36653_11_gram232_rightRows.map Grid.ofRows
private theorem box36653_11_gram232_right_eq : splitChild? row36653Orientation.signs box36653_11_gram232_run0 0 0 0 5 (186899799350856) true = box36653_11_gram232_right := by decide +kernel

private def box36653_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram232_left.bind (run row36653Orientation.signs 8 0x64a8a68561846052405154806520612064a8a685605240515480815021506520))).map Grid.toRows)
private def box36653_11_gram233_run0 : Option (Grid 11) := box36653_11_gram233_run0Rows.map Grid.ofRows
private theorem box36653_11_gram233_run0_eq : (box36653_11_gram232_left.bind (run row36653Orientation.signs 8 0x64a8a68561846052405154806520612064a8a685605240515480815021506520)) = box36653_11_gram233_run0 := by decide +kernel

private def box36653_11_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram233_run0.bind (run row36653Orientation.signs 8 0x64a8a685618460524051548065206120))).map Grid.toRows)
private def box36653_11_gram233_run8 : Option (Grid 11) := box36653_11_gram233_run8Rows.map Grid.ofRows
private theorem box36653_11_gram233_run8_eq : (box36653_11_gram233_run0.bind (run row36653Orientation.signs 8 0x64a8a685618460524051548065206120)) = box36653_11_gram233_run8 := by decide +kernel

private theorem box36653_11_gram233_run : box36653_11_gram232_left.bind (run row36653Orientation.signs 16 0x64a8a68561846052405154806520612064a8a685605240515480815021506520) = box36653_11_gram233_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x64a8a68561846052405154806520612064a8a685605240515480815021506520 box36653_11_gram233_run0_eq (box36653_11_gram233_run8_eq)

private def box36653_11_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram233_run8 0 0 0 8 (37184014893587) false).map Grid.toRows)
private def box36653_11_gram233_left : Option (Grid 11) := box36653_11_gram233_leftRows.map Grid.ofRows
private theorem box36653_11_gram233_left_eq : splitChild? row36653Orientation.signs box36653_11_gram233_run8 0 0 0 8 (37184014893587) false = box36653_11_gram233_left := by decide +kernel

private def box36653_11_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram233_run8 0 0 0 8 (37184014893587) true).map Grid.toRows)
private def box36653_11_gram233_right : Option (Grid 11) := box36653_11_gram233_rightRows.map Grid.ofRows
private theorem box36653_11_gram233_right_eq : splitChild? row36653Orientation.signs box36653_11_gram233_run8 0 0 0 8 (37184014893587) true = box36653_11_gram233_right := by decide +kernel

private def box36653_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram233_left.bind (run row36653Orientation.signs 8 0x63213160612032102186618460836180318082508150))).map Grid.toRows)
private def box36653_11_gram234_run0 : Option (Grid 11) := box36653_11_gram234_run0Rows.map Grid.ofRows
private theorem box36653_11_gram234_run0_eq : (box36653_11_gram233_left.bind (run row36653Orientation.signs 8 0x63213160612032102186618460836180318082508150)) = box36653_11_gram234_run0 := by decide +kernel

private def box36653_11_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram234_run0.bind (run row36653Orientation.signs 3 0x632131606120))).map Grid.toRows)
private def box36653_11_gram234_run8 : Option (Grid 11) := box36653_11_gram234_run8Rows.map Grid.ofRows
private theorem box36653_11_gram234_run8_eq : (box36653_11_gram234_run0.bind (run row36653Orientation.signs 3 0x632131606120)) = box36653_11_gram234_run8 := by decide +kernel

private theorem box36653_11_gram234_run : box36653_11_gram233_left.bind (run row36653Orientation.signs 11 0x63213160612032102186618460836180318082508150) = box36653_11_gram234_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x63213160612032102186618460836180318082508150 box36653_11_gram234_run0_eq (box36653_11_gram234_run8_eq)

def box36653_11_gram234 : Tree 11 := .close 11 0x63213160612032102186618460836180318082508150
private theorem box36653_11_gram234_checked : box36653_11_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram234_run (by decide +kernel)

private def box36653_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram233_right.bind (run row36653Orientation.signs 8 0x32818261326161803180814040866184643143806180318082508150))).map Grid.toRows)
private def box36653_11_gram235_run0 : Option (Grid 11) := box36653_11_gram235_run0Rows.map Grid.ofRows
private theorem box36653_11_gram235_run0_eq : (box36653_11_gram233_right.bind (run row36653Orientation.signs 8 0x32818261326161803180814040866184643143806180318082508150)) = box36653_11_gram235_run0 := by decide +kernel

private def box36653_11_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram235_run0.bind (run row36653Orientation.signs 6 0x328182613261618031808140))).map Grid.toRows)
private def box36653_11_gram235_run8 : Option (Grid 11) := box36653_11_gram235_run8Rows.map Grid.ofRows
private theorem box36653_11_gram235_run8_eq : (box36653_11_gram235_run0.bind (run row36653Orientation.signs 6 0x328182613261618031808140)) = box36653_11_gram235_run8 := by decide +kernel

private theorem box36653_11_gram235_run : box36653_11_gram233_right.bind (run row36653Orientation.signs 14 0x32818261326161803180814040866184643143806180318082508150) = box36653_11_gram235_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32818261326161803180814040866184643143806180318082508150 box36653_11_gram235_run0_eq (box36653_11_gram235_run8_eq)

def box36653_11_gram235 : Tree 11 := .close 14 0x32818261326161803180814040866184643143806180318082508150
private theorem box36653_11_gram235_checked : box36653_11_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram233_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram235_run (by decide +kernel)

def box36653_11_gram233 : Tree 11 := .split 16 0x64a8a68561846052405154806520612064a8a685605240515480815021506520 0 8 (37184014893587) box36653_11_gram234 box36653_11_gram235
private theorem box36653_11_gram233_checked : box36653_11_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram232_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram233_run box36653_11_gram233_left_eq box36653_11_gram233_right_eq box36653_11_gram234_checked box36653_11_gram235_checked

private def box36653_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram232_right.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a6856052825065208210605240515480815021506520))).map Grid.toRows)
private def box36653_11_gram236_run0 : Option (Grid 11) := box36653_11_gram236_run0Rows.map Grid.ofRows
private theorem box36653_11_gram236_run0_eq : (box36653_11_gram232_right.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a6856052825065208210605240515480815021506520)) = box36653_11_gram236_run0 := by decide +kernel

private def box36653_11_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram236_run0.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a68560528250))).map Grid.toRows)
private def box36653_11_gram236_run8 : Option (Grid 11) := box36653_11_gram236_run8Rows.map Grid.ofRows
private theorem box36653_11_gram236_run8_eq : (box36653_11_gram236_run0.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a68560528250)) = box36653_11_gram236_run8 := by decide +kernel

private def box36653_11_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram236_run8.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685))).map Grid.toRows)
private def box36653_11_gram236_run16 : Option (Grid 11) := box36653_11_gram236_run16Rows.map Grid.ofRows
private theorem box36653_11_gram236_run16_eq : (box36653_11_gram236_run8.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685)) = box36653_11_gram236_run16 := by decide +kernel

private def box36653_11_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram236_run16.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a685))).map Grid.toRows)
private def box36653_11_gram236_run24 : Option (Grid 11) := box36653_11_gram236_run24Rows.map Grid.ofRows
private theorem box36653_11_gram236_run24_eq : (box36653_11_gram236_run16.bind (run row36653Orientation.signs 8 0x4286a68564a24251548065204286a68564a2605265204286a685)) = box36653_11_gram236_run24 := by decide +kernel

private def box36653_11_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram236_run24.bind (run row36653Orientation.signs 5 0x4286a68564a242515480))).map Grid.toRows)
private def box36653_11_gram236_run32 : Option (Grid 11) := box36653_11_gram236_run32Rows.map Grid.ofRows
private theorem box36653_11_gram236_run32_eq : (box36653_11_gram236_run24.bind (run row36653Orientation.signs 5 0x4286a68564a242515480)) = box36653_11_gram236_run32 := by decide +kernel

private theorem box36653_11_gram236_run : box36653_11_gram232_right.bind (run row36653Orientation.signs 37 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a6856052825065208210605240515480815021506520) = box36653_11_gram236_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a6856052825065208210605240515480815021506520 box36653_11_gram236_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a68560528250 box36653_11_gram236_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685 box36653_11_gram236_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x4286a68564a24251548065204286a68564a2605265204286a685 box36653_11_gram236_run24_eq (box36653_11_gram236_run32_eq))))

private def box36653_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram236_run32 0 0 0 8 (37184014893587) false).map Grid.toRows)
private def box36653_11_gram236_left : Option (Grid 11) := box36653_11_gram236_leftRows.map Grid.ofRows
private theorem box36653_11_gram236_left_eq : splitChild? row36653Orientation.signs box36653_11_gram236_run32 0 0 0 8 (37184014893587) false = box36653_11_gram236_left := by decide +kernel

private def box36653_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram236_run32 0 0 0 8 (37184014893587) true).map Grid.toRows)
private def box36653_11_gram236_right : Option (Grid 11) := box36653_11_gram236_rightRows.map Grid.ofRows
private theorem box36653_11_gram236_right_eq : splitChild? row36653Orientation.signs box36653_11_gram236_run32 0 0 0 8 (37184014893587) true = box36653_11_gram236_right := by decide +kernel

private def box36653_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram236_left.bind (run row36653Orientation.signs 8 0x80328261326131808140612040866184608364a260524251548082508150))).map Grid.toRows)
private def box36653_11_gram237_run0 : Option (Grid 11) := box36653_11_gram237_run0Rows.map Grid.ofRows
private theorem box36653_11_gram237_run0_eq : (box36653_11_gram236_left.bind (run row36653Orientation.signs 8 0x80328261326131808140612040866184608364a260524251548082508150)) = box36653_11_gram237_run0 := by decide +kernel

private def box36653_11_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram237_run0.bind (run row36653Orientation.signs 7 0x8032826132613180814061204086))).map Grid.toRows)
private def box36653_11_gram237_run8 : Option (Grid 11) := box36653_11_gram237_run8Rows.map Grid.ofRows
private theorem box36653_11_gram237_run8_eq : (box36653_11_gram237_run0.bind (run row36653Orientation.signs 7 0x8032826132613180814061204086)) = box36653_11_gram237_run8 := by decide +kernel

private theorem box36653_11_gram237_run : box36653_11_gram236_left.bind (run row36653Orientation.signs 15 0x80328261326131808140612040866184608364a260524251548082508150) = box36653_11_gram237_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80328261326131808140612040866184608364a260524251548082508150 box36653_11_gram237_run0_eq (box36653_11_gram237_run8_eq)

def box36653_11_gram237 : Tree 11 := .close 15 0x80328261326131808140612040866184608364a260524251548082508150
private theorem box36653_11_gram237_checked : box36653_11_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram236_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram237_run (by decide +kernel)

private def box36653_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram236_right.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864613240516480318081405410408664a2425154804286408564a24251405154806120))).map Grid.toRows)
private def box36653_11_gram238_run0 : Option (Grid 11) := box36653_11_gram238_run0Rows.map Grid.ofRows
private theorem box36653_11_gram238_run0_eq : (box36653_11_gram236_right.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864613240516480318081405410408664a2425154804286408564a24251405154806120)) = box36653_11_gram238_run0 := by decide +kernel

private def box36653_11_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram238_run0.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864613240516480318081405410408664a24251))).map Grid.toRows)
private def box36653_11_gram238_run8 : Option (Grid 11) := box36653_11_gram238_run8Rows.map Grid.ofRows
private theorem box36653_11_gram238_run8_eq : (box36653_11_gram238_run0.bind (run row36653Orientation.signs 8 0x42104286218640866194918460849864613240516480318081405410408664a24251)) = box36653_11_gram238_run8 := by decide +kernel

private def box36653_11_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram238_run8.bind (run row36653Orientation.signs 8 0x421042862186408661949184608498646132))).map Grid.toRows)
private def box36653_11_gram238_run16 : Option (Grid 11) := box36653_11_gram238_run16Rows.map Grid.ofRows
private theorem box36653_11_gram238_run16_eq : (box36653_11_gram238_run8.bind (run row36653Orientation.signs 8 0x421042862186408661949184608498646132)) = box36653_11_gram238_run16 := by decide +kernel

private def box36653_11_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram238_run16.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_11_gram238_run24 : Option (Grid 11) := box36653_11_gram238_run24Rows.map Grid.ofRows
private theorem box36653_11_gram238_run24_eq : (box36653_11_gram238_run16.bind (run row36653Orientation.signs 1 0x4210)) = box36653_11_gram238_run24 := by decide +kernel

private theorem box36653_11_gram238_run : box36653_11_gram236_right.bind (run row36653Orientation.signs 25 0x42104286218640866194918460849864613240516480318081405410408664a2425154804286408564a24251405154806120) = box36653_11_gram238_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x42104286218640866194918460849864613240516480318081405410408664a2425154804286408564a24251405154806120 box36653_11_gram238_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x42104286218640866194918460849864613240516480318081405410408664a24251 box36653_11_gram238_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x421042862186408661949184608498646132 box36653_11_gram238_run16_eq (box36653_11_gram238_run24_eq)))

def box36653_11_gram238 : Tree 11 := .close 25 0x42104286218640866194918460849864613240516480318081405410408664a2425154804286408564a24251405154806120
private theorem box36653_11_gram238_checked : box36653_11_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram236_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram238_run (by decide +kernel)

def box36653_11_gram236 : Tree 11 := .split 37 0x4286a68564a24251548065204286a68564a2605265204286a68564a2605242514051548065204286a685605240515480652064a8a6856052825065208210605240515480815021506520 0 8 (37184014893587) box36653_11_gram237 box36653_11_gram238
private theorem box36653_11_gram236_checked : box36653_11_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram232_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram236_run box36653_11_gram236_left_eq box36653_11_gram236_right_eq box36653_11_gram237_checked box36653_11_gram238_checked

def box36653_11_gram232 : Tree 11 := .split 1 0x6052 0 5 (186899799350856) box36653_11_gram233 box36653_11_gram236
private theorem box36653_11_gram232_checked : box36653_11_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram230_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram232_run box36653_11_gram232_left_eq box36653_11_gram232_right_eq box36653_11_gram233_checked box36653_11_gram236_checked

def box36653_11_gram230 : Tree 11 := .split 2 0x65a8a285 0 8 (24707699522148) box36653_11_gram231 box36653_11_gram232
private theorem box36653_11_gram230_checked : box36653_11_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram229_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram230_run box36653_11_gram230_left_eq box36653_11_gram230_right_eq box36653_11_gram231_checked box36653_11_gram232_checked

private theorem box36653_11_gram239_run : box36653_11_gram229_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram229_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram229_right

private def box36653_11_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram229_right 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram239_left : Option (Grid 11) := box36653_11_gram239_leftRows.map Grid.ofRows
private theorem box36653_11_gram239_left_eq : splitChild? row36653Orientation.signs box36653_11_gram229_right 0 0 0 8 (24707699522148) false = box36653_11_gram239_left := by decide +kernel

private def box36653_11_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram229_right 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram239_right : Option (Grid 11) := box36653_11_gram239_rightRows.map Grid.ofRows
private theorem box36653_11_gram239_right_eq : splitChild? row36653Orientation.signs box36653_11_gram229_right 0 0 0 8 (24707699522148) true = box36653_11_gram239_right := by decide +kernel

private def box36653_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram239_left.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685a085a05260526520a285608382508150))).map Grid.toRows)
private def box36653_11_gram240_run0 : Option (Grid 11) := box36653_11_gram240_run0Rows.map Grid.ofRows
private theorem box36653_11_gram240_run0_eq : (box36653_11_gram239_left.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685a085a05260526520a285608382508150)) = box36653_11_gram240_run0 := by decide +kernel

private def box36653_11_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram240_run0.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685))).map Grid.toRows)
private def box36653_11_gram240_run8 : Option (Grid 11) := box36653_11_gram240_run8Rows.map Grid.ofRows
private theorem box36653_11_gram240_run8_eq : (box36653_11_gram240_run0.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685)) = box36653_11_gram240_run8 := by decide +kernel

private def box36653_11_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram240_run8.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a6806480814054104210428640866052405164806520541040864051))).map Grid.toRows)
private def box36653_11_gram240_run16 : Option (Grid 11) := box36653_11_gram240_run16Rows.map Grid.ofRows
private theorem box36653_11_gram240_run16_eq : (box36653_11_gram240_run8.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a6806480814054104210428640866052405164806520541040864051)) = box36653_11_gram240_run16 := by decide +kernel

private def box36653_11_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram240_run16.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a68064808140541042104286))).map Grid.toRows)
private def box36653_11_gram240_run24 : Option (Grid 11) := box36653_11_gram240_run24Rows.map Grid.ofRows
private theorem box36653_11_gram240_run24_eq : (box36653_11_gram240_run16.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a68064808140541042104286)) = box36653_11_gram240_run24 := by decide +kernel

private def box36653_11_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram240_run24.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052))).map Grid.toRows)
private def box36653_11_gram240_run32 : Option (Grid 11) := box36653_11_gram240_run32Rows.map Grid.ofRows
private theorem box36653_11_gram240_run32_eq : (box36653_11_gram240_run24.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052)) = box36653_11_gram240_run32 := by decide +kernel

private def box36653_11_gram240_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram240_run32.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140))).map Grid.toRows)
private def box36653_11_gram240_run40 : Option (Grid 11) := box36653_11_gram240_run40Rows.map Grid.ofRows
private theorem box36653_11_gram240_run40_eq : (box36653_11_gram240_run32.bind (run row36653Orientation.signs 8 0xa16565a4618465828162a14282618140)) = box36653_11_gram240_run40 := by decide +kernel

private theorem box36653_11_gram240_run : box36653_11_gram239_left.bind (run row36653Orientation.signs 48 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685a085a05260526520a285608382508150) = box36653_11_gram240_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685a085a05260526520a285608382508150 box36653_11_gram240_run0_eq (run_from_eq row36653Orientation.signs 8 32 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685 box36653_11_gram240_run8_eq (run_from_eq row36653Orientation.signs 8 24 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a6806480814054104210428640866052405164806520541040864051 box36653_11_gram240_run16_eq (run_from_eq row36653Orientation.signs 8 16 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a68064808140541042104286 box36653_11_gram240_run24_eq (run_from_eq row36653Orientation.signs 8 8 0xa16565a4618465828162a14282618140541042104286218681a561a561844052 box36653_11_gram240_run32_eq (box36653_11_gram240_run40_eq)))))

def box36653_11_gram240 : Tree 11 := .close 48 0xa16565a4618465828162a14282618140541042104286218681a561a561844052a1424051a680648081405410421042864086605240516480652054104086405164a054104086605264a0a6806520a685a085a05260526520a285608382508150
private theorem box36653_11_gram240_checked : box36653_11_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram240_run (by decide +kernel)

private def box36653_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram239_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_11_gram241_run0 : Option (Grid 11) := box36653_11_gram241_run0Rows.map Grid.ofRows
private theorem box36653_11_gram241_run0_eq : (box36653_11_gram239_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_11_gram241_run0 := by decide +kernel

private theorem box36653_11_gram241_run : box36653_11_gram239_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_11_gram241_run0 :=
  box36653_11_gram241_run0_eq

private def box36653_11_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram241_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram241_left : Option (Grid 11) := box36653_11_gram241_leftRows.map Grid.ofRows
private theorem box36653_11_gram241_left_eq : splitChild? row36653Orientation.signs box36653_11_gram241_run0 0 0 0 5 (186899799350856) false = box36653_11_gram241_left := by decide +kernel

private def box36653_11_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram241_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram241_right : Option (Grid 11) := box36653_11_gram241_rightRows.map Grid.ofRows
private theorem box36653_11_gram241_right_eq : splitChild? row36653Orientation.signs box36653_11_gram241_run0 0 0 0 5 (186899799350856) true = box36653_11_gram241_right := by decide +kernel

private def box36653_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram241_left.bind (run row36653Orientation.signs 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685a285a0856582a0523180825081502150))).map Grid.toRows)
private def box36653_11_gram242_run0 : Option (Grid 11) := box36653_11_gram242_run0Rows.map Grid.ofRows
private theorem box36653_11_gram242_run0_eq : (box36653_11_gram241_left.bind (run row36653Orientation.signs 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685a285a0856582a0523180825081502150)) = box36653_11_gram242_run0 := by decide +kernel

private def box36653_11_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram242_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685))).map Grid.toRows)
private def box36653_11_gram242_run8 : Option (Grid 11) := box36653_11_gram242_run8Rows.map Grid.ofRows
private theorem box36653_11_gram242_run8_eq : (box36653_11_gram242_run0.bind (run row36653Orientation.signs 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685)) = box36653_11_gram242_run8 := by decide +kernel

private def box36653_11_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram242_run8.bind (run row36653Orientation.signs 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a2))).map Grid.toRows)
private def box36653_11_gram242_run16 : Option (Grid 11) := box36653_11_gram242_run16Rows.map Grid.ofRows
private theorem box36653_11_gram242_run16_eq : (box36653_11_gram242_run8.bind (run row36653Orientation.signs 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a2)) = box36653_11_gram242_run16 := by decide +kernel

private def box36653_11_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram242_run16.bind (run row36653Orientation.signs 8 0x63216120321060a46184a08381623162))).map Grid.toRows)
private def box36653_11_gram242_run24 : Option (Grid 11) := box36653_11_gram242_run24Rows.map Grid.ofRows
private theorem box36653_11_gram242_run24_eq : (box36653_11_gram242_run16.bind (run row36653Orientation.signs 8 0x63216120321060a46184a08381623162)) = box36653_11_gram242_run24 := by decide +kernel

private theorem box36653_11_gram242_run : box36653_11_gram241_left.bind (run row36653Orientation.signs 32 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685a285a0856582a0523180825081502150) = box36653_11_gram242_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685a285a0856582a0523180825081502150 box36653_11_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685 box36653_11_gram242_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a2 box36653_11_gram242_run16_eq (box36653_11_gram242_run24_eq)))

def box36653_11_gram242 : Tree 11 := .close 32 0x63216120321060a46184a083816231626052653264a053a8a3656184a08361a25380a18061205310321064a8a386a685a285a0856582a0523180825081502150
private theorem box36653_11_gram242_checked : box36653_11_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram241_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram242_run (by decide +kernel)

private def box36653_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram241_right.bind (run row36653Orientation.signs 4 0xa052a28582502150))).map Grid.toRows)
private def box36653_11_gram243_run0 : Option (Grid 11) := box36653_11_gram243_run0Rows.map Grid.ofRows
private theorem box36653_11_gram243_run0_eq : (box36653_11_gram241_right.bind (run row36653Orientation.signs 4 0xa052a28582502150)) = box36653_11_gram243_run0 := by decide +kernel

private theorem box36653_11_gram243_run : box36653_11_gram241_right.bind (run row36653Orientation.signs 4 0xa052a28582502150) = box36653_11_gram243_run0 :=
  box36653_11_gram243_run0_eq

private def box36653_11_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram243_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram243_left : Option (Grid 11) := box36653_11_gram243_leftRows.map Grid.ofRows
private theorem box36653_11_gram243_left_eq : splitChild? row36653Orientation.signs box36653_11_gram243_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram243_left := by decide +kernel

private def box36653_11_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram243_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram243_right : Option (Grid 11) := box36653_11_gram243_rightRows.map Grid.ofRows
private theorem box36653_11_gram243_right_eq : splitChild? row36653Orientation.signs box36653_11_gram243_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram243_right := by decide +kernel

private def box36653_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram243_left.bind (run row36653Orientation.signs 8 0x8032826132613180612060a4618460a264a0a685a285a085658282508150))).map Grid.toRows)
private def box36653_11_gram244_run0 : Option (Grid 11) := box36653_11_gram244_run0Rows.map Grid.ofRows
private theorem box36653_11_gram244_run0_eq : (box36653_11_gram243_left.bind (run row36653Orientation.signs 8 0x8032826132613180612060a4618460a264a0a685a285a085658282508150)) = box36653_11_gram244_run0 := by decide +kernel

private def box36653_11_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram244_run0.bind (run row36653Orientation.signs 7 0x8032826132613180612060a46184))).map Grid.toRows)
private def box36653_11_gram244_run8 : Option (Grid 11) := box36653_11_gram244_run8Rows.map Grid.ofRows
private theorem box36653_11_gram244_run8_eq : (box36653_11_gram244_run0.bind (run row36653Orientation.signs 7 0x8032826132613180612060a46184)) = box36653_11_gram244_run8 := by decide +kernel

private theorem box36653_11_gram244_run : box36653_11_gram243_left.bind (run row36653Orientation.signs 15 0x8032826132613180612060a4618460a264a0a685a285a085658282508150) = box36653_11_gram244_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x8032826132613180612060a4618460a264a0a685a285a085658282508150 box36653_11_gram244_run0_eq (box36653_11_gram244_run8_eq)

def box36653_11_gram244 : Tree 11 := .close 15 0x8032826132613180612060a4618460a264a0a685a285a085658282508150
private theorem box36653_11_gram244_checked : box36653_11_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram243_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram244_run (by decide +kernel)

private def box36653_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram243_right.bind (run row36653Orientation.signs 8 0xa261a621618461a2615264a0a180a685a285a0856582408182508150))).map Grid.toRows)
private def box36653_11_gram245_run0 : Option (Grid 11) := box36653_11_gram245_run0Rows.map Grid.ofRows
private theorem box36653_11_gram245_run0_eq : (box36653_11_gram243_right.bind (run row36653Orientation.signs 8 0xa261a621618461a2615264a0a180a685a285a0856582408182508150)) = box36653_11_gram245_run0 := by decide +kernel

private def box36653_11_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram245_run0.bind (run row36653Orientation.signs 6 0xa261a621618461a2615264a0))).map Grid.toRows)
private def box36653_11_gram245_run8 : Option (Grid 11) := box36653_11_gram245_run8Rows.map Grid.ofRows
private theorem box36653_11_gram245_run8_eq : (box36653_11_gram245_run0.bind (run row36653Orientation.signs 6 0xa261a621618461a2615264a0)) = box36653_11_gram245_run8 := by decide +kernel

private theorem box36653_11_gram245_run : box36653_11_gram243_right.bind (run row36653Orientation.signs 14 0xa261a621618461a2615264a0a180a685a285a0856582408182508150) = box36653_11_gram245_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa261a621618461a2615264a0a180a685a285a0856582408182508150 box36653_11_gram245_run0_eq (box36653_11_gram245_run8_eq)

def box36653_11_gram245 : Tree 11 := .close 14 0xa261a621618461a2615264a0a180a685a285a0856582408182508150
private theorem box36653_11_gram245_checked : box36653_11_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram243_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram245_run (by decide +kernel)

def box36653_11_gram243 : Tree 11 := .split 4 0xa052a28582502150 5 8 (-112041907122223) box36653_11_gram244 box36653_11_gram245
private theorem box36653_11_gram243_checked : box36653_11_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram241_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram243_run box36653_11_gram243_left_eq box36653_11_gram243_right_eq box36653_11_gram244_checked box36653_11_gram245_checked

def box36653_11_gram241 : Tree 11 := .split 2 0xa2858250 0 5 (186899799350856) box36653_11_gram242 box36653_11_gram243
private theorem box36653_11_gram241_checked : box36653_11_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram239_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram241_run box36653_11_gram241_left_eq box36653_11_gram241_right_eq box36653_11_gram242_checked box36653_11_gram243_checked

def box36653_11_gram239 : Tree 11 := .split 0 0x0 0 8 (24707699522148) box36653_11_gram240 box36653_11_gram241
private theorem box36653_11_gram239_checked : box36653_11_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram229_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram239_run box36653_11_gram239_left_eq box36653_11_gram239_right_eq box36653_11_gram240_checked box36653_11_gram241_checked

def box36653_11_gram229 : Tree 11 := .split 1 0x2150 5 8 (-124518222493662) box36653_11_gram230 box36653_11_gram239
private theorem box36653_11_gram229_checked : box36653_11_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram217_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram229_run box36653_11_gram229_left_eq box36653_11_gram229_right_eq box36653_11_gram230_checked box36653_11_gram239_checked

def box36653_11_gram217 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram218 box36653_11_gram229
private theorem box36653_11_gram217_checked : box36653_11_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram213_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram217_run box36653_11_gram217_left_eq box36653_11_gram217_right_eq box36653_11_gram218_checked box36653_11_gram229_checked

def box36653_11_gram213 : Tree 11 := .split 1 0xa083 5 8 (-149470853236540) box36653_11_gram214 box36653_11_gram217
theorem box36653_11_gram213_checked : box36653_11_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram212_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram213_run box36653_11_gram213_left_eq box36653_11_gram213_right_eq box36653_11_gram214_checked box36653_11_gram217_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
