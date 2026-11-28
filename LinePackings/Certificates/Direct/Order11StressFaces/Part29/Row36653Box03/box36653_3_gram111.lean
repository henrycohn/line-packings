module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram110_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram111_run0 : Option (Grid 11) := box36653_3_gram111_run0Rows.map Grid.ofRows
private theorem box36653_3_gram111_run0_eq : (box36653_3_gram110_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram111_run0 := by decide +kernel

private theorem box36653_3_gram111_run : box36653_3_gram110_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram111_run0 :=
  box36653_3_gram111_run0_eq

private def box36653_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram111_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram111_left : Option (Grid 11) := box36653_3_gram111_leftRows.map Grid.ofRows
private theorem box36653_3_gram111_left_eq : splitChild? row36653Orientation.signs box36653_3_gram111_run0 0 0 0 8 (41571745234831) false = box36653_3_gram111_left := by decide +kernel

private def box36653_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram111_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram111_right : Option (Grid 11) := box36653_3_gram111_rightRows.map Grid.ofRows
private theorem box36653_3_gram111_right_eq : splitChild? row36653Orientation.signs box36653_3_gram111_run0 0 0 0 8 (41571745234831) true = box36653_3_gram111_right := by decide +kernel

private def box36653_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram111_left.bind (run row36653Orientation.signs 2 0xa0836083))).map Grid.toRows)
private def box36653_3_gram112_run0 : Option (Grid 11) := box36653_3_gram112_run0Rows.map Grid.ofRows
private theorem box36653_3_gram112_run0_eq : (box36653_3_gram111_left.bind (run row36653Orientation.signs 2 0xa0836083)) = box36653_3_gram112_run0 := by decide +kernel

private theorem box36653_3_gram112_run : box36653_3_gram111_left.bind (run row36653Orientation.signs 2 0xa0836083) = box36653_3_gram112_run0 :=
  box36653_3_gram112_run0_eq

private def box36653_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram112_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram112_left : Option (Grid 11) := box36653_3_gram112_leftRows.map Grid.ofRows
private theorem box36653_3_gram112_left_eq : splitChild? row36653Orientation.signs box36653_3_gram112_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram112_left := by decide +kernel

private def box36653_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram112_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram112_right : Option (Grid 11) := box36653_3_gram112_rightRows.map Grid.ofRows
private theorem box36653_3_gram112_right_eq : splitChild? row36653Orientation.signs box36653_3_gram112_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram112_right := by decide +kernel

private def box36653_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram112_left.bind (run row36653Orientation.signs 8 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360a685a0526520a2856052821065a881a5))).map Grid.toRows)
private def box36653_3_gram113_run0 : Option (Grid 11) := box36653_3_gram113_run0Rows.map Grid.ofRows
private theorem box36653_3_gram113_run0_eq : (box36653_3_gram112_left.bind (run row36653Orientation.signs 8 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360a685a0526520a2856052821065a881a5)) = box36653_3_gram113_run0 := by decide +kernel

private def box36653_3_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram113_run0.bind (run row36653Orientation.signs 8 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360))).map Grid.toRows)
private def box36653_3_gram113_run8 : Option (Grid 11) := box36653_3_gram113_run8Rows.map Grid.ofRows
private theorem box36653_3_gram113_run8_eq : (box36653_3_gram113_run0.bind (run row36653Orientation.signs 8 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360)) = box36653_3_gram113_run8 := by decide +kernel

private def box36653_3_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram113_run8.bind (run row36653Orientation.signs 8 0xa064a054a0636052405165a0a6805410))).map Grid.toRows)
private def box36653_3_gram113_run16 : Option (Grid 11) := box36653_3_gram113_run16Rows.map Grid.ofRows
private theorem box36653_3_gram113_run16_eq : (box36653_3_gram113_run8.bind (run row36653Orientation.signs 8 0xa064a054a0636052405165a0a6805410)) = box36653_3_gram113_run16 := by decide +kernel

private theorem box36653_3_gram113_run : box36653_3_gram112_left.bind (run row36653Orientation.signs 24 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360a685a0526520a2856052821065a881a5) = box36653_3_gram113_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360a685a0526520a2856052821065a881a5 box36653_3_gram113_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360 box36653_3_gram113_run8_eq (box36653_3_gram113_run16_eq))

def box36653_3_gram113 : Tree 11 := .close 24 0xa064a054a0636052405165a0a680541050a8408680a5a065a06364a0a680a360a685a0526520a2856052821065a881a5
private theorem box36653_3_gram113_checked : box36653_3_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram112_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram113_run (by decide +kernel)

private def box36653_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram112_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_3_gram114_run0 : Option (Grid 11) := box36653_3_gram114_run0Rows.map Grid.ofRows
private theorem box36653_3_gram114_run0_eq : (box36653_3_gram112_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_3_gram114_run0 := by decide +kernel

private theorem box36653_3_gram114_run : box36653_3_gram112_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_3_gram114_run0 :=
  box36653_3_gram114_run0_eq

private def box36653_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram114_run0 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram114_left : Option (Grid 11) := box36653_3_gram114_leftRows.map Grid.ofRows
private theorem box36653_3_gram114_left_eq : splitChild? row36653Orientation.signs box36653_3_gram114_run0 0 0 0 5 (118754469714581) false = box36653_3_gram114_left := by decide +kernel

private def box36653_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram114_run0 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram114_right : Option (Grid 11) := box36653_3_gram114_rightRows.map Grid.ofRows
private theorem box36653_3_gram114_right_eq : splitChild? row36653Orientation.signs box36653_3_gram114_run0 0 0 0 5 (118754469714581) true = box36653_3_gram114_right := by decide +kernel

private def box36653_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram114_left.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a685658282506120312082103210318081502150))).map Grid.toRows)
private def box36653_3_gram115_run0 : Option (Grid 11) := box36653_3_gram115_run0Rows.map Grid.ofRows
private theorem box36653_3_gram115_run0_eq : (box36653_3_gram114_left.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a685658282506120312082103210318081502150)) = box36653_3_gram115_run0 := by decide +kernel

private def box36653_3_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram115_run0.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a6856582))).map Grid.toRows)
private def box36653_3_gram115_run8 : Option (Grid 11) := box36653_3_gram115_run8Rows.map Grid.ofRows
private theorem box36653_3_gram115_run8_eq : (box36653_3_gram115_run0.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a6856582)) = box36653_3_gram115_run8 := by decide +kernel

private def box36653_3_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram115_run8.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532321053a8a685a3653152653261323250))).map Grid.toRows)
private def box36653_3_gram115_run16 : Option (Grid 11) := box36653_3_gram115_run16Rows.map Grid.ofRows
private theorem box36653_3_gram115_run16_eq : (box36653_3_gram115_run8.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532321053a8a685a3653152653261323250)) = box36653_3_gram115_run16 := by decide +kernel

private def box36653_3_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram115_run16.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532))).map Grid.toRows)
private def box36653_3_gram115_run24 : Option (Grid 11) := box36653_3_gram115_run24Rows.map Grid.ofRows
private theorem box36653_3_gram115_run24_eq : (box36653_3_gram115_run16.bind (run row36653Orientation.signs 8 0xa6416120a685a1656184645360536532)) = box36653_3_gram115_run24 := by decide +kernel

private theorem box36653_3_gram115_run : box36653_3_gram114_left.bind (run row36653Orientation.signs 32 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a685658282506120312082103210318081502150) = box36653_3_gram115_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a685658282506120312082103210318081502150 box36653_3_gram115_run0_eq (run_from_eq row36653Orientation.signs 8 16 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a6856582 box36653_3_gram115_run8_eq (run_from_eq row36653Orientation.signs 8 8 0xa6416120a685a1656184645360536532321053a8a685a3653152653261323250 box36653_3_gram115_run16_eq (box36653_3_gram115_run24_eq)))

def box36653_3_gram115 : Tree 11 := .close 32 0xa6416120a685a1656184645360536532321053a8a685a365315265326132325053a8a380a085a0525310a286a685658282506120312082103210318081502150
private theorem box36653_3_gram115_checked : box36653_3_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram114_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram115_run (by decide +kernel)

private def box36653_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram114_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram116_run0 : Option (Grid 11) := box36653_3_gram116_run0Rows.map Grid.ofRows
private theorem box36653_3_gram116_run0_eq : (box36653_3_gram114_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram116_run0 := by decide +kernel

private theorem box36653_3_gram116_run : box36653_3_gram114_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram116_run0 :=
  box36653_3_gram116_run0_eq

private def box36653_3_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram116_run0 0 0 0 8 (15844170408247) false).map Grid.toRows)
private def box36653_3_gram116_left : Option (Grid 11) := box36653_3_gram116_leftRows.map Grid.ofRows
private theorem box36653_3_gram116_left_eq : splitChild? row36653Orientation.signs box36653_3_gram116_run0 0 0 0 8 (15844170408247) false = box36653_3_gram116_left := by decide +kernel

private def box36653_3_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram116_run0 0 0 0 8 (15844170408247) true).map Grid.toRows)
private def box36653_3_gram116_right : Option (Grid 11) := box36653_3_gram116_rightRows.map Grid.ofRows
private theorem box36653_3_gram116_right_eq : splitChild? row36653Orientation.signs box36653_3_gram116_run0 0 0 0 8 (15844170408247) true = box36653_3_gram116_right := by decide +kernel

private def box36653_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram116_left.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a853a8a386a286a6856582318082508150))).map Grid.toRows)
private def box36653_3_gram117_run0 : Option (Grid 11) := box36653_3_gram117_run0Rows.map Grid.ofRows
private theorem box36653_3_gram117_run0_eq : (box36653_3_gram116_left.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a853a8a386a286a6856582318082508150)) = box36653_3_gram117_run0 := by decide +kernel

private def box36653_3_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram117_run0.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a8))).map Grid.toRows)
private def box36653_3_gram117_run8 : Option (Grid 11) := box36653_3_gram117_run8Rows.map Grid.ofRows
private theorem box36653_3_gram117_run8_eq : (box36653_3_gram117_run0.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a8)) = box36653_3_gram117_run8 := by decide +kernel

private def box36653_3_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram117_run8.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184))).map Grid.toRows)
private def box36653_3_gram117_run16 : Option (Grid 11) := box36653_3_gram117_run16Rows.map Grid.ofRows
private theorem box36653_3_gram117_run16_eq : (box36653_3_gram117_run8.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184)) = box36653_3_gram117_run16 := by decide +kernel

private def box36653_3_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram117_run16.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680))).map Grid.toRows)
private def box36653_3_gram117_run24 : Option (Grid 11) := box36653_3_gram117_run24Rows.map Grid.ofRows
private theorem box36653_3_gram117_run24_eq : (box36653_3_gram117_run16.bind (run row36653Orientation.signs 8 0x541054a6408660846532603264a14051a680)) = box36653_3_gram117_run24 := by decide +kernel

private def box36653_3_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram117_run24.bind (run row36653Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36653_3_gram117_run32 : Option (Grid 11) := box36653_3_gram117_run32Rows.map Grid.ofRows
private theorem box36653_3_gram117_run32_eq : (box36653_3_gram117_run24.bind (run row36653Orientation.signs 1 0x5410)) = box36653_3_gram117_run32 := by decide +kernel

private theorem box36653_3_gram117_run : box36653_3_gram116_left.bind (run row36653Orientation.signs 33 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a853a8a386a286a6856582318082508150) = box36653_3_gram117_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a853a8a386a286a6856582318082508150 box36653_3_gram117_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a8 box36653_3_gram117_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184 box36653_3_gram117_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x541054a6408660846532603264a14051a680 box36653_3_gram117_run24_eq (box36653_3_gram117_run32_eq))))

def box36653_3_gram117 : Tree 11 := .close 33 0x541054a6408660846532603264a14051a680a18064a853a854a6a685a085a3656184a05280526532613261205310321064a853a8a386a286a6856582318082508150
private theorem box36653_3_gram117_checked : box36653_3_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram116_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram117_run (by decide +kernel)

private def box36653_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram116_right.bind (run row36653Orientation.signs 7 0x80a5a083a380a085a052a2868250))).map Grid.toRows)
private def box36653_3_gram118_run0 : Option (Grid 11) := box36653_3_gram118_run0Rows.map Grid.ofRows
private theorem box36653_3_gram118_run0_eq : (box36653_3_gram116_right.bind (run row36653Orientation.signs 7 0x80a5a083a380a085a052a2868250)) = box36653_3_gram118_run0 := by decide +kernel

private theorem box36653_3_gram118_run : box36653_3_gram116_right.bind (run row36653Orientation.signs 7 0x80a5a083a380a085a052a2868250) = box36653_3_gram118_run0 :=
  box36653_3_gram118_run0_eq

def box36653_3_gram118 : Tree 11 := .close 7 0x80a5a083a380a085a052a2868250
private theorem box36653_3_gram118_checked : box36653_3_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram116_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram118_run (by decide +kernel)

def box36653_3_gram116 : Tree 11 := .split 1 0x2150 0 8 (15844170408247) box36653_3_gram117 box36653_3_gram118
private theorem box36653_3_gram116_checked : box36653_3_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram114_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram116_run box36653_3_gram116_left_eq box36653_3_gram116_right_eq box36653_3_gram117_checked box36653_3_gram118_checked

def box36653_3_gram114 : Tree 11 := .split 1 0xa285 0 5 (118754469714581) box36653_3_gram115 box36653_3_gram116
private theorem box36653_3_gram114_checked : box36653_3_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram112_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram114_run box36653_3_gram114_left_eq box36653_3_gram114_right_eq box36653_3_gram115_checked box36653_3_gram116_checked

def box36653_3_gram112 : Tree 11 := .split 2 0xa0836083 5 8 (-144482044541166) box36653_3_gram113 box36653_3_gram114
private theorem box36653_3_gram112_checked : box36653_3_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram111_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram112_run box36653_3_gram112_left_eq box36653_3_gram112_right_eq box36653_3_gram113_checked box36653_3_gram114_checked

private def box36653_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram111_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram119_run0 : Option (Grid 11) := box36653_3_gram119_run0Rows.map Grid.ofRows
private theorem box36653_3_gram119_run0_eq : (box36653_3_gram111_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram119_run0 := by decide +kernel

private theorem box36653_3_gram119_run : box36653_3_gram111_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram119_run0 :=
  box36653_3_gram119_run0_eq

private def box36653_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram119_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram119_left : Option (Grid 11) := box36653_3_gram119_leftRows.map Grid.ofRows
private theorem box36653_3_gram119_left_eq : splitChild? row36653Orientation.signs box36653_3_gram119_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram119_left := by decide +kernel

private def box36653_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram119_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram119_right : Option (Grid 11) := box36653_3_gram119_rightRows.map Grid.ofRows
private theorem box36653_3_gram119_right_eq : splitChild? row36653Orientation.signs box36653_3_gram119_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram119_right := by decide +kernel

private def box36653_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram119_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5))).map Grid.toRows)
private def box36653_3_gram120_run0 : Option (Grid 11) := box36653_3_gram120_run0Rows.map Grid.ofRows
private theorem box36653_3_gram120_run0_eq : (box36653_3_gram119_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5)) = box36653_3_gram120_run0 := by decide +kernel

private theorem box36653_3_gram120_run : box36653_3_gram119_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5) = box36653_3_gram120_run0 :=
  box36653_3_gram120_run0_eq

private def box36653_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram120_run0 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram120_left : Option (Grid 11) := box36653_3_gram120_leftRows.map Grid.ofRows
private theorem box36653_3_gram120_left_eq : splitChild? row36653Orientation.signs box36653_3_gram120_run0 0 0 0 5 (118754469714581) false = box36653_3_gram120_left := by decide +kernel

private def box36653_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram120_run0 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram120_right : Option (Grid 11) := box36653_3_gram120_rightRows.map Grid.ofRows
private theorem box36653_3_gram120_right_eq : splitChild? row36653Orientation.signs box36653_3_gram120_run0 0 0 0 5 (118754469714581) true = box36653_3_gram120_right := by decide +kernel

private def box36653_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram120_left.bind (run row36653Orientation.signs 8 0x80a550a4a054a06360526530541053a8a386408664a0a680a054a052a285821081502150))).map Grid.toRows)
private def box36653_3_gram121_run0 : Option (Grid 11) := box36653_3_gram121_run0Rows.map Grid.ofRows
private theorem box36653_3_gram121_run0_eq : (box36653_3_gram120_left.bind (run row36653Orientation.signs 8 0x80a550a4a054a06360526530541053a8a386408664a0a680a054a052a285821081502150)) = box36653_3_gram121_run0 := by decide +kernel

private def box36653_3_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram121_run0.bind (run row36653Orientation.signs 8 0x80a550a4a054a06360526530541053a8a3864086))).map Grid.toRows)
private def box36653_3_gram121_run8 : Option (Grid 11) := box36653_3_gram121_run8Rows.map Grid.ofRows
private theorem box36653_3_gram121_run8_eq : (box36653_3_gram121_run0.bind (run row36653Orientation.signs 8 0x80a550a4a054a06360526530541053a8a3864086)) = box36653_3_gram121_run8 := by decide +kernel

private def box36653_3_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram121_run8.bind (run row36653Orientation.signs 2 0x80a550a4))).map Grid.toRows)
private def box36653_3_gram121_run16 : Option (Grid 11) := box36653_3_gram121_run16Rows.map Grid.ofRows
private theorem box36653_3_gram121_run16_eq : (box36653_3_gram121_run8.bind (run row36653Orientation.signs 2 0x80a550a4)) = box36653_3_gram121_run16 := by decide +kernel

private theorem box36653_3_gram121_run : box36653_3_gram120_left.bind (run row36653Orientation.signs 18 0x80a550a4a054a06360526530541053a8a386408664a0a680a054a052a285821081502150) = box36653_3_gram121_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x80a550a4a054a06360526530541053a8a386408664a0a680a054a052a285821081502150 box36653_3_gram121_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x80a550a4a054a06360526530541053a8a3864086 box36653_3_gram121_run8_eq (box36653_3_gram121_run16_eq))

def box36653_3_gram121 : Tree 11 := .close 18 0x80a550a4a054a06360526530541053a8a386408664a0a680a054a052a285821081502150
private theorem box36653_3_gram121_checked : box36653_3_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram120_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram121_run (by decide +kernel)

private def box36653_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram120_right.bind (run row36653Orientation.signs 8 0x80646052648065405410408664a0a685605240516520))).map Grid.toRows)
private def box36653_3_gram122_run0 : Option (Grid 11) := box36653_3_gram122_run0Rows.map Grid.ofRows
private theorem box36653_3_gram122_run0_eq : (box36653_3_gram120_right.bind (run row36653Orientation.signs 8 0x80646052648065405410408664a0a685605240516520)) = box36653_3_gram122_run0 := by decide +kernel

private def box36653_3_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram122_run0.bind (run row36653Orientation.signs 3 0x806460526480))).map Grid.toRows)
private def box36653_3_gram122_run8 : Option (Grid 11) := box36653_3_gram122_run8Rows.map Grid.ofRows
private theorem box36653_3_gram122_run8_eq : (box36653_3_gram122_run0.bind (run row36653Orientation.signs 3 0x806460526480)) = box36653_3_gram122_run8 := by decide +kernel

private theorem box36653_3_gram122_run : box36653_3_gram120_right.bind (run row36653Orientation.signs 11 0x80646052648065405410408664a0a685605240516520) = box36653_3_gram122_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80646052648065405410408664a0a685605240516520 box36653_3_gram122_run0_eq (box36653_3_gram122_run8_eq)

def box36653_3_gram122 : Tree 11 := .close 11 0x80646052648065405410408664a0a685605240516520
private theorem box36653_3_gram122_checked : box36653_3_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram120_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram122_run (by decide +kernel)

def box36653_3_gram120 : Tree 11 := .split 7 0xa052a685a285605265a854a882a5 0 5 (118754469714581) box36653_3_gram121 box36653_3_gram122
private theorem box36653_3_gram120_checked : box36653_3_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram119_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram120_run box36653_3_gram120_left_eq box36653_3_gram120_right_eq box36653_3_gram121_checked box36653_3_gram122_checked

private def box36653_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram119_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_3_gram123_run0 : Option (Grid 11) := box36653_3_gram123_run0Rows.map Grid.ofRows
private theorem box36653_3_gram123_run0_eq : (box36653_3_gram119_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_3_gram123_run0 := by decide +kernel

private theorem box36653_3_gram123_run : box36653_3_gram119_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_3_gram123_run0 :=
  box36653_3_gram123_run0_eq

private def box36653_3_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram123_run0 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram123_left : Option (Grid 11) := box36653_3_gram123_leftRows.map Grid.ofRows
private theorem box36653_3_gram123_left_eq : splitChild? row36653Orientation.signs box36653_3_gram123_run0 0 0 0 5 (118754469714581) false = box36653_3_gram123_left := by decide +kernel

private def box36653_3_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram123_run0 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram123_right : Option (Grid 11) := box36653_3_gram123_rightRows.map Grid.ofRows
private theorem box36653_3_gram123_right_eq : splitChild? row36653Orientation.signs box36653_3_gram123_run0 0 0 0 5 (118754469714581) true = box36653_3_gram123_right := by decide +kernel

private def box36653_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram123_left.bind (run row36653Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box36653_3_gram124_run0 : Option (Grid 11) := box36653_3_gram124_run0Rows.map Grid.ofRows
private theorem box36653_3_gram124_run0_eq : (box36653_3_gram123_left.bind (run row36653Orientation.signs 2 0xa0522150)) = box36653_3_gram124_run0 := by decide +kernel

private theorem box36653_3_gram124_run : box36653_3_gram123_left.bind (run row36653Orientation.signs 2 0xa0522150) = box36653_3_gram124_run0 :=
  box36653_3_gram124_run0_eq

private def box36653_3_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram124_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram124_left : Option (Grid 11) := box36653_3_gram124_leftRows.map Grid.ofRows
private theorem box36653_3_gram124_left_eq : splitChild? row36653Orientation.signs box36653_3_gram124_run0 0 0 0 8 (67299320061414) false = box36653_3_gram124_left := by decide +kernel

private def box36653_3_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram124_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram124_right : Option (Grid 11) := box36653_3_gram124_rightRows.map Grid.ofRows
private theorem box36653_3_gram124_right_eq : splitChild? row36653Orientation.signs box36653_3_gram124_run0 0 0 0 8 (67299320061414) true = box36653_3_gram124_right := by decide +kernel

private def box36653_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram124_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram125_run0 : Option (Grid 11) := box36653_3_gram125_run0Rows.map Grid.ofRows
private theorem box36653_3_gram125_run0_eq : (box36653_3_gram124_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram125_run0 := by decide +kernel

private theorem box36653_3_gram125_run : box36653_3_gram124_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram125_run0 :=
  box36653_3_gram125_run0_eq

private def box36653_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram125_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram125_left : Option (Grid 11) := box36653_3_gram125_leftRows.map Grid.ofRows
private theorem box36653_3_gram125_left_eq : splitChild? row36653Orientation.signs box36653_3_gram125_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram125_left := by decide +kernel

private def box36653_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram125_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram125_right : Option (Grid 11) := box36653_3_gram125_rightRows.map Grid.ofRows
private theorem box36653_3_gram125_right_eq : splitChild? row36653Orientation.signs box36653_3_gram125_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram125_right := by decide +kernel

private def box36653_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram125_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_3_gram126_run0 : Option (Grid 11) := box36653_3_gram126_run0Rows.map Grid.ofRows
private theorem box36653_3_gram126_run0_eq : (box36653_3_gram125_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_3_gram126_run0 := by decide +kernel

private theorem box36653_3_gram126_run : box36653_3_gram125_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_3_gram126_run0 :=
  box36653_3_gram126_run0_eq

def box36653_3_gram126 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_3_gram126_checked : box36653_3_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram126_run (by decide +kernel)

private def box36653_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram125_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_3_gram127_run0 : Option (Grid 11) := box36653_3_gram127_run0Rows.map Grid.ofRows
private theorem box36653_3_gram127_run0_eq : (box36653_3_gram125_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_3_gram127_run0 := by decide +kernel

private theorem box36653_3_gram127_run : box36653_3_gram125_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_3_gram127_run0 :=
  box36653_3_gram127_run0_eq

def box36653_3_gram127 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_3_gram127_checked : box36653_3_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram125_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram127_run (by decide +kernel)

def box36653_3_gram125 : Tree 11 := .split 1 0xa083 5 8 (-118754469714583) box36653_3_gram126 box36653_3_gram127
private theorem box36653_3_gram125_checked : box36653_3_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram124_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram125_run box36653_3_gram125_left_eq box36653_3_gram125_right_eq box36653_3_gram126_checked box36653_3_gram127_checked

private def box36653_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram124_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150))).map Grid.toRows)
private def box36653_3_gram128_run0 : Option (Grid 11) := box36653_3_gram128_run0Rows.map Grid.ofRows
private theorem box36653_3_gram128_run0_eq : (box36653_3_gram124_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150)) = box36653_3_gram128_run0 := by decide +kernel

private theorem box36653_3_gram128_run : box36653_3_gram124_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150) = box36653_3_gram128_run0 :=
  box36653_3_gram128_run0_eq

private def box36653_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram128_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram128_left : Option (Grid 11) := box36653_3_gram128_leftRows.map Grid.ofRows
private theorem box36653_3_gram128_left_eq : splitChild? row36653Orientation.signs box36653_3_gram128_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram128_left := by decide +kernel

private def box36653_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram128_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram128_right : Option (Grid 11) := box36653_3_gram128_rightRows.map Grid.ofRows
private theorem box36653_3_gram128_right_eq : splitChild? row36653Orientation.signs box36653_3_gram128_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram128_right := by decide +kernel

private def box36653_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram128_left.bind (run row36653Orientation.signs 5 0x50a880a5a085a052a285))).map Grid.toRows)
private def box36653_3_gram129_run0 : Option (Grid 11) := box36653_3_gram129_run0Rows.map Grid.ofRows
private theorem box36653_3_gram129_run0_eq : (box36653_3_gram128_left.bind (run row36653Orientation.signs 5 0x50a880a5a085a052a285)) = box36653_3_gram129_run0 := by decide +kernel

private theorem box36653_3_gram129_run : box36653_3_gram128_left.bind (run row36653Orientation.signs 5 0x50a880a5a085a052a285) = box36653_3_gram129_run0 :=
  box36653_3_gram129_run0_eq

def box36653_3_gram129 : Tree 11 := .close 5 0x50a880a5a085a052a285
private theorem box36653_3_gram129_checked : box36653_3_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram128_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram129_run (by decide +kernel)

private def box36653_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram128_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_3_gram130_run0 : Option (Grid 11) := box36653_3_gram130_run0Rows.map Grid.ofRows
private theorem box36653_3_gram130_run0_eq : (box36653_3_gram128_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_3_gram130_run0 := by decide +kernel

private theorem box36653_3_gram130_run : box36653_3_gram128_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_3_gram130_run0 :=
  box36653_3_gram130_run0_eq

def box36653_3_gram130 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_3_gram130_checked : box36653_3_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram128_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram130_run (by decide +kernel)

def box36653_3_gram128 : Tree 11 := .split 5 0x53108210a08331808150 5 8 (-118754469714583) box36653_3_gram129 box36653_3_gram130
private theorem box36653_3_gram128_checked : box36653_3_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram124_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram128_run box36653_3_gram128_left_eq box36653_3_gram128_right_eq box36653_3_gram129_checked box36653_3_gram130_checked

def box36653_3_gram124 : Tree 11 := .split 2 0xa0522150 0 8 (67299320061414) box36653_3_gram125 box36653_3_gram128
private theorem box36653_3_gram124_checked : box36653_3_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram123_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram124_run box36653_3_gram124_left_eq box36653_3_gram124_right_eq box36653_3_gram125_checked box36653_3_gram128_checked

private def box36653_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram123_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_3_gram131_run0 : Option (Grid 11) := box36653_3_gram131_run0Rows.map Grid.ofRows
private theorem box36653_3_gram131_run0_eq : (box36653_3_gram123_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_3_gram131_run0 := by decide +kernel

private theorem box36653_3_gram131_run : box36653_3_gram123_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_3_gram131_run0 :=
  box36653_3_gram131_run0_eq

private def box36653_3_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram131_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram131_left : Option (Grid 11) := box36653_3_gram131_leftRows.map Grid.ofRows
private theorem box36653_3_gram131_left_eq : splitChild? row36653Orientation.signs box36653_3_gram131_run0 0 0 0 8 (67299320061414) false = box36653_3_gram131_left := by decide +kernel

private def box36653_3_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram131_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram131_right : Option (Grid 11) := box36653_3_gram131_rightRows.map Grid.ofRows
private theorem box36653_3_gram131_right_eq : splitChild? row36653Orientation.signs box36653_3_gram131_run0 0 0 0 8 (67299320061414) true = box36653_3_gram131_right := by decide +kernel

private def box36653_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram131_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_3_gram132_run0 : Option (Grid 11) := box36653_3_gram132_run0Rows.map Grid.ofRows
private theorem box36653_3_gram132_run0_eq : (box36653_3_gram131_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_3_gram132_run0 := by decide +kernel

private theorem box36653_3_gram132_run : box36653_3_gram131_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_3_gram132_run0 :=
  box36653_3_gram132_run0_eq

private def box36653_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram132_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram132_left : Option (Grid 11) := box36653_3_gram132_leftRows.map Grid.ofRows
private theorem box36653_3_gram132_left_eq : splitChild? row36653Orientation.signs box36653_3_gram132_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram132_left := by decide +kernel

private def box36653_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram132_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram132_right : Option (Grid 11) := box36653_3_gram132_rightRows.map Grid.ofRows
private theorem box36653_3_gram132_right_eq : splitChild? row36653Orientation.signs box36653_3_gram132_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram132_right := by decide +kernel

private def box36653_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram132_left.bind (run row36653Orientation.signs 8 0x30a880a5a085a365a083a0525380531065a853a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_3_gram133_run0 : Option (Grid 11) := box36653_3_gram133_run0Rows.map Grid.ofRows
private theorem box36653_3_gram133_run0_eq : (box36653_3_gram132_left.bind (run row36653Orientation.signs 8 0x30a880a5a085a365a083a0525380531065a853a8a386a685a2856582318082508150)) = box36653_3_gram133_run0 := by decide +kernel

private def box36653_3_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram133_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a365a083a0525380531065a8))).map Grid.toRows)
private def box36653_3_gram133_run8 : Option (Grid 11) := box36653_3_gram133_run8Rows.map Grid.ofRows
private theorem box36653_3_gram133_run8_eq : (box36653_3_gram133_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a365a083a0525380531065a8)) = box36653_3_gram133_run8 := by decide +kernel

private def box36653_3_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram133_run8.bind (run row36653Orientation.signs 1 0x30a8))).map Grid.toRows)
private def box36653_3_gram133_run16 : Option (Grid 11) := box36653_3_gram133_run16Rows.map Grid.ofRows
private theorem box36653_3_gram133_run16_eq : (box36653_3_gram133_run8.bind (run row36653Orientation.signs 1 0x30a8)) = box36653_3_gram133_run16 := by decide +kernel

private theorem box36653_3_gram133_run : box36653_3_gram132_left.bind (run row36653Orientation.signs 17 0x30a880a5a085a365a083a0525380531065a853a8a386a685a2856582318082508150) = box36653_3_gram133_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x30a880a5a085a365a083a0525380531065a853a8a386a685a2856582318082508150 box36653_3_gram133_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x30a880a5a085a365a083a0525380531065a8 box36653_3_gram133_run8_eq (box36653_3_gram133_run16_eq))

def box36653_3_gram133 : Tree 11 := .close 17 0x30a880a5a085a365a083a0525380531065a853a8a386a685a2856582318082508150
private theorem box36653_3_gram133_checked : box36653_3_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram132_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram133_run (by decide +kernel)

private def box36653_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram132_right.bind (run row36653Orientation.signs 8 0xa263a653a2536532538032508530321053a8a386a685a28565825380318082508150))).map Grid.toRows)
private def box36653_3_gram134_run0 : Option (Grid 11) := box36653_3_gram134_run0Rows.map Grid.ofRows
private theorem box36653_3_gram134_run0_eq : (box36653_3_gram132_right.bind (run row36653Orientation.signs 8 0xa263a653a2536532538032508530321053a8a386a685a28565825380318082508150)) = box36653_3_gram134_run0 := by decide +kernel

private def box36653_3_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram134_run0.bind (run row36653Orientation.signs 8 0xa263a653a2536532538032508530321053a8))).map Grid.toRows)
private def box36653_3_gram134_run8 : Option (Grid 11) := box36653_3_gram134_run8Rows.map Grid.ofRows
private theorem box36653_3_gram134_run8_eq : (box36653_3_gram134_run0.bind (run row36653Orientation.signs 8 0xa263a653a2536532538032508530321053a8)) = box36653_3_gram134_run8 := by decide +kernel

private def box36653_3_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram134_run8.bind (run row36653Orientation.signs 1 0xa263))).map Grid.toRows)
private def box36653_3_gram134_run16 : Option (Grid 11) := box36653_3_gram134_run16Rows.map Grid.ofRows
private theorem box36653_3_gram134_run16_eq : (box36653_3_gram134_run8.bind (run row36653Orientation.signs 1 0xa263)) = box36653_3_gram134_run16 := by decide +kernel

private theorem box36653_3_gram134_run : box36653_3_gram132_right.bind (run row36653Orientation.signs 17 0xa263a653a2536532538032508530321053a8a386a685a28565825380318082508150) = box36653_3_gram134_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa263a653a2536532538032508530321053a8a386a685a28565825380318082508150 box36653_3_gram134_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa263a653a2536532538032508530321053a8 box36653_3_gram134_run8_eq (box36653_3_gram134_run16_eq))

def box36653_3_gram134 : Tree 11 := .close 17 0xa263a653a2536532538032508530321053a8a386a685a28565825380318082508150
private theorem box36653_3_gram134_checked : box36653_3_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram132_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram134_run (by decide +kernel)

def box36653_3_gram132 : Tree 11 := .split 3 0x531031808150 5 8 (-118754469714583) box36653_3_gram133 box36653_3_gram134
private theorem box36653_3_gram132_checked : box36653_3_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram131_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram132_run box36653_3_gram132_left_eq box36653_3_gram132_right_eq box36653_3_gram133_checked box36653_3_gram134_checked

private theorem box36653_3_gram135_run : box36653_3_gram131_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram131_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram131_right

private def box36653_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram131_right 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram135_left : Option (Grid 11) := box36653_3_gram135_leftRows.map Grid.ofRows
private theorem box36653_3_gram135_left_eq : splitChild? row36653Orientation.signs box36653_3_gram131_right 0 0 5 8 (-118754469714583) false = box36653_3_gram135_left := by decide +kernel

private def box36653_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram131_right 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram135_right : Option (Grid 11) := box36653_3_gram135_rightRows.map Grid.ofRows
private theorem box36653_3_gram135_right_eq : splitChild? row36653Orientation.signs box36653_3_gram131_right 0 0 5 8 (-118754469714583) true = box36653_3_gram135_right := by decide +kernel

private def box36653_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram135_left.bind (run row36653Orientation.signs 8 0x4086605264a0a680651060526510618464a06120a685a052605265a8a2858150))).map Grid.toRows)
private def box36653_3_gram136_run0 : Option (Grid 11) := box36653_3_gram136_run0Rows.map Grid.ofRows
private theorem box36653_3_gram136_run0_eq : (box36653_3_gram135_left.bind (run row36653Orientation.signs 8 0x4086605264a0a680651060526510618464a06120a685a052605265a8a2858150)) = box36653_3_gram136_run0 := by decide +kernel

private def box36653_3_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram136_run0.bind (run row36653Orientation.signs 8 0x4086605264a0a6806510605265106184))).map Grid.toRows)
private def box36653_3_gram136_run8 : Option (Grid 11) := box36653_3_gram136_run8Rows.map Grid.ofRows
private theorem box36653_3_gram136_run8_eq : (box36653_3_gram136_run0.bind (run row36653Orientation.signs 8 0x4086605264a0a6806510605265106184)) = box36653_3_gram136_run8 := by decide +kernel

private theorem box36653_3_gram136_run : box36653_3_gram135_left.bind (run row36653Orientation.signs 16 0x4086605264a0a680651060526510618464a06120a685a052605265a8a2858150) = box36653_3_gram136_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4086605264a0a680651060526510618464a06120a685a052605265a8a2858150 box36653_3_gram136_run0_eq (box36653_3_gram136_run8_eq)

def box36653_3_gram136 : Tree 11 := .close 16 0x4086605264a0a680651060526510618464a06120a685a052605265a8a2858150
private theorem box36653_3_gram136_checked : box36653_3_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram135_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram136_run (by decide +kernel)

private def box36653_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram135_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_3_gram137_run0 : Option (Grid 11) := box36653_3_gram137_run0Rows.map Grid.ofRows
private theorem box36653_3_gram137_run0_eq : (box36653_3_gram135_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_3_gram137_run0 := by decide +kernel

private def box36653_3_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram137_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_3_gram137_run8 : Option (Grid 11) := box36653_3_gram137_run8Rows.map Grid.ofRows
private theorem box36653_3_gram137_run8_eq : (box36653_3_gram137_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_3_gram137_run8 := by decide +kernel

private theorem box36653_3_gram137_run : box36653_3_gram135_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_3_gram137_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_3_gram137_run0_eq (box36653_3_gram137_run8_eq)

def box36653_3_gram137 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_3_gram137_checked : box36653_3_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram137_run (by decide +kernel)

def box36653_3_gram135 : Tree 11 := .split 0 0x0 5 8 (-118754469714583) box36653_3_gram136 box36653_3_gram137
private theorem box36653_3_gram135_checked : box36653_3_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram131_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram135_run box36653_3_gram135_left_eq box36653_3_gram135_right_eq box36653_3_gram136_checked box36653_3_gram137_checked

def box36653_3_gram131 : Tree 11 := .split 2 0x40512150 0 8 (67299320061414) box36653_3_gram132 box36653_3_gram135
private theorem box36653_3_gram131_checked : box36653_3_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram123_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram131_run box36653_3_gram131_left_eq box36653_3_gram131_right_eq box36653_3_gram132_checked box36653_3_gram135_checked

def box36653_3_gram123 : Tree 11 := .split 1 0xa285 0 5 (118754469714581) box36653_3_gram124 box36653_3_gram131
private theorem box36653_3_gram123_checked : box36653_3_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram119_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram123_run box36653_3_gram123_left_eq box36653_3_gram123_right_eq box36653_3_gram124_checked box36653_3_gram131_checked

def box36653_3_gram119 : Tree 11 := .split 1 0xa083 5 8 (-144482044541166) box36653_3_gram120 box36653_3_gram123
private theorem box36653_3_gram119_checked : box36653_3_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram111_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram119_run box36653_3_gram119_left_eq box36653_3_gram119_right_eq box36653_3_gram120_checked box36653_3_gram123_checked

def box36653_3_gram111 : Tree 11 := .split 1 0x2150 0 8 (41571745234831) box36653_3_gram112 box36653_3_gram119
theorem box36653_3_gram111_checked : box36653_3_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram111_run box36653_3_gram111_left_eq box36653_3_gram111_right_eq box36653_3_gram112_checked box36653_3_gram119_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
