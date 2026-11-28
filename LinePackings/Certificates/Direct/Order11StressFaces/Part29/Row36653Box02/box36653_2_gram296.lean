module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram268_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_2_gram296_run0 : Option (Grid 11) := box36653_2_gram296_run0Rows.map Grid.ofRows
private theorem box36653_2_gram296_run0_eq : (box36653_2_gram268_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_2_gram296_run0 := by decide +kernel

private theorem box36653_2_gram296_run : box36653_2_gram268_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_2_gram296_run0 :=
  box36653_2_gram296_run0_eq

private def box36653_2_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram296_run0 0 0 0 8 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram296_left : Option (Grid 11) := box36653_2_gram296_leftRows.map Grid.ofRows
private theorem box36653_2_gram296_left_eq : splitChild? row36653Orientation.signs box36653_2_gram296_run0 0 0 0 8 (143861397634743) false = box36653_2_gram296_left := by decide +kernel

private def box36653_2_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram296_run0 0 0 0 8 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram296_right : Option (Grid 11) := box36653_2_gram296_rightRows.map Grid.ofRows
private theorem box36653_2_gram296_right_eq : splitChild? row36653Orientation.signs box36653_2_gram296_run0 0 0 0 8 (143861397634743) true = box36653_2_gram296_right := by decide +kernel

private def box36653_2_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram296_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_2_gram297_run0 : Option (Grid 11) := box36653_2_gram297_run0Rows.map Grid.ofRows
private theorem box36653_2_gram297_run0_eq : (box36653_2_gram296_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_2_gram297_run0 := by decide +kernel

private theorem box36653_2_gram297_run : box36653_2_gram296_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_2_gram297_run0 :=
  box36653_2_gram297_run0_eq

private def box36653_2_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram297_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram297_left : Option (Grid 11) := box36653_2_gram297_leftRows.map Grid.ofRows
private theorem box36653_2_gram297_left_eq : splitChild? row36653Orientation.signs box36653_2_gram297_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram297_left := by decide +kernel

private def box36653_2_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram297_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram297_right : Option (Grid 11) := box36653_2_gram297_rightRows.map Grid.ofRows
private theorem box36653_2_gram297_right_eq : splitChild? row36653Orientation.signs box36653_2_gram297_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram297_right := by decide +kernel

private theorem box36653_2_gram298_run : box36653_2_gram297_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram297_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram297_left

private def box36653_2_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram297_left 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram298_left : Option (Grid 11) := box36653_2_gram298_leftRows.map Grid.ofRows
private theorem box36653_2_gram298_left_eq : splitChild? row36653Orientation.signs box36653_2_gram297_left 0 0 0 5 (169684363381540) false = box36653_2_gram298_left := by decide +kernel

private def box36653_2_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram297_left 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram298_right : Option (Grid 11) := box36653_2_gram298_rightRows.map Grid.ofRows
private theorem box36653_2_gram298_right_eq : splitChild? row36653Orientation.signs box36653_2_gram297_left 0 0 0 5 (169684363381540) true = box36653_2_gram298_right := by decide +kernel

private def box36653_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram298_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram299_run0 : Option (Grid 11) := box36653_2_gram299_run0Rows.map Grid.ofRows
private theorem box36653_2_gram299_run0_eq : (box36653_2_gram298_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram299_run0 := by decide +kernel

private theorem box36653_2_gram299_run : box36653_2_gram298_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram299_run0 :=
  box36653_2_gram299_run0_eq

private def box36653_2_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram299_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram299_left : Option (Grid 11) := box36653_2_gram299_leftRows.map Grid.ofRows
private theorem box36653_2_gram299_left_eq : splitChild? row36653Orientation.signs box36653_2_gram299_run0 0 0 0 8 (118038431887946) false = box36653_2_gram299_left := by decide +kernel

private def box36653_2_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram299_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram299_right : Option (Grid 11) := box36653_2_gram299_rightRows.map Grid.ofRows
private theorem box36653_2_gram299_right_eq : splitChild? row36653Orientation.signs box36653_2_gram299_run0 0 0 0 8 (118038431887946) true = box36653_2_gram299_right := by decide +kernel

private def box36653_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram299_left.bind (run row36653Orientation.signs 4 0xa083531031808150))).map Grid.toRows)
private def box36653_2_gram300_run0 : Option (Grid 11) := box36653_2_gram300_run0Rows.map Grid.ofRows
private theorem box36653_2_gram300_run0_eq : (box36653_2_gram299_left.bind (run row36653Orientation.signs 4 0xa083531031808150)) = box36653_2_gram300_run0 := by decide +kernel

private theorem box36653_2_gram300_run : box36653_2_gram299_left.bind (run row36653Orientation.signs 4 0xa083531031808150) = box36653_2_gram300_run0 :=
  box36653_2_gram300_run0_eq

private def box36653_2_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram300_run0 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram300_left : Option (Grid 11) := box36653_2_gram300_leftRows.map Grid.ofRows
private theorem box36653_2_gram300_left_eq : splitChild? row36653Orientation.signs box36653_2_gram300_run0 0 0 5 8 (-66392500394355) false = box36653_2_gram300_left := by decide +kernel

private def box36653_2_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram300_run0 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram300_right : Option (Grid 11) := box36653_2_gram300_rightRows.map Grid.ofRows
private theorem box36653_2_gram300_right_eq : splitChild? row36653Orientation.signs box36653_2_gram300_run0 0 0 5 8 (-66392500394355) true = box36653_2_gram300_right := by decide +kernel

private def box36653_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram300_left.bind (run row36653Orientation.signs 8 0x53a8a38443804210405154a1a285a1858250))).map Grid.toRows)
private def box36653_2_gram301_run0 : Option (Grid 11) := box36653_2_gram301_run0Rows.map Grid.ofRows
private theorem box36653_2_gram301_run0_eq : (box36653_2_gram300_left.bind (run row36653Orientation.signs 8 0x53a8a38443804210405154a1a285a1858250)) = box36653_2_gram301_run0 := by decide +kernel

private def box36653_2_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram301_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram301_run8 : Option (Grid 11) := box36653_2_gram301_run8Rows.map Grid.ofRows
private theorem box36653_2_gram301_run8_eq : (box36653_2_gram301_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram301_run8 := by decide +kernel

private theorem box36653_2_gram301_run : box36653_2_gram300_left.bind (run row36653Orientation.signs 9 0x53a8a38443804210405154a1a285a1858250) = box36653_2_gram301_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a38443804210405154a1a285a1858250 box36653_2_gram301_run0_eq (box36653_2_gram301_run8_eq)

private def box36653_2_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram301_run8 0 0 0 5 (156772880508141) false).map Grid.toRows)
private def box36653_2_gram301_left : Option (Grid 11) := box36653_2_gram301_leftRows.map Grid.ofRows
private theorem box36653_2_gram301_left_eq : splitChild? row36653Orientation.signs box36653_2_gram301_run8 0 0 0 5 (156772880508141) false = box36653_2_gram301_left := by decide +kernel

private def box36653_2_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram301_run8 0 0 0 5 (156772880508141) true).map Grid.toRows)
private def box36653_2_gram301_right : Option (Grid 11) := box36653_2_gram301_rightRows.map Grid.ofRows
private theorem box36653_2_gram301_right_eq : splitChild? row36653Orientation.signs box36653_2_gram301_run8 0 0 0 5 (156772880508141) true = box36653_2_gram301_right := by decide +kernel

private def box36653_2_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram301_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a042405142314286a2853285546364536582a05253803180825081502150))).map Grid.toRows)
private def box36653_2_gram302_run0 : Option (Grid 11) := box36653_2_gram302_run0Rows.map Grid.ofRows
private theorem box36653_2_gram302_run0_eq : (box36653_2_gram301_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a042405142314286a2853285546364536582a05253803180825081502150)) = box36653_2_gram302_run0 := by decide +kernel

private def box36653_2_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram302_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a042405142314286a28532855463))).map Grid.toRows)
private def box36653_2_gram302_run8 : Option (Grid 11) := box36653_2_gram302_run8Rows.map Grid.ofRows
private theorem box36653_2_gram302_run8_eq : (box36653_2_gram302_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a342a042405142314286a28532855463)) = box36653_2_gram302_run8 := by decide +kernel

private def box36653_2_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram302_run8.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_2_gram302_run16 : Option (Grid 11) := box36653_2_gram302_run16Rows.map Grid.ofRows
private theorem box36653_2_gram302_run16_eq : (box36653_2_gram302_run8.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_2_gram302_run16 := by decide +kernel

private theorem box36653_2_gram302_run : box36653_2_gram301_left.bind (run row36653Orientation.signs 19 0x80a5a085a083a342a042405142314286a2853285546364536582a05253803180825081502150) = box36653_2_gram302_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x80a5a085a083a342a042405142314286a2853285546364536582a05253803180825081502150 box36653_2_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80a5a085a083a342a042405142314286a28532855463 box36653_2_gram302_run8_eq (box36653_2_gram302_run16_eq))

def box36653_2_gram302 : Tree 11 := .close 19 0x80a5a085a083a342a042405142314286a2853285546364536582a05253803180825081502150
private theorem box36653_2_gram302_checked : box36653_2_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram301_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram302_run (by decide +kernel)

private def box36653_2_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram301_right.bind (run row36653Orientation.signs 6 0x53a8a3406120a052a2858250))).map Grid.toRows)
private def box36653_2_gram303_run0 : Option (Grid 11) := box36653_2_gram303_run0Rows.map Grid.ofRows
private theorem box36653_2_gram303_run0_eq : (box36653_2_gram301_right.bind (run row36653Orientation.signs 6 0x53a8a3406120a052a2858250)) = box36653_2_gram303_run0 := by decide +kernel

private theorem box36653_2_gram303_run : box36653_2_gram301_right.bind (run row36653Orientation.signs 6 0x53a8a3406120a052a2858250) = box36653_2_gram303_run0 :=
  box36653_2_gram303_run0_eq

private def box36653_2_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram303_run0 0 0 0 8 (105126949014548) false).map Grid.toRows)
private def box36653_2_gram303_left : Option (Grid 11) := box36653_2_gram303_leftRows.map Grid.ofRows
private theorem box36653_2_gram303_left_eq : splitChild? row36653Orientation.signs box36653_2_gram303_run0 0 0 0 8 (105126949014548) false = box36653_2_gram303_left := by decide +kernel

private def box36653_2_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram303_run0 0 0 0 8 (105126949014548) true).map Grid.toRows)
private def box36653_2_gram303_right : Option (Grid 11) := box36653_2_gram303_rightRows.map Grid.ofRows
private theorem box36653_2_gram303_right_eq : splitChild? row36653Orientation.signs box36653_2_gram303_run0 0 0 0 8 (105126949014548) true = box36653_2_gram303_right := by decide +kernel

private def box36653_2_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram303_left.bind (run row36653Orientation.signs 8 0x83a5a385a35454315380438031808150))).map Grid.toRows)
private def box36653_2_gram304_run0 : Option (Grid 11) := box36653_2_gram304_run0Rows.map Grid.ofRows
private theorem box36653_2_gram304_run0_eq : (box36653_2_gram303_left.bind (run row36653Orientation.signs 8 0x83a5a385a35454315380438031808150)) = box36653_2_gram304_run0 := by decide +kernel

private theorem box36653_2_gram304_run : box36653_2_gram303_left.bind (run row36653Orientation.signs 8 0x83a5a385a35454315380438031808150) = box36653_2_gram304_run0 :=
  box36653_2_gram304_run0_eq

def box36653_2_gram304 : Tree 11 := .close 8 0x83a5a385a35454315380438031808150
private theorem box36653_2_gram304_checked : box36653_2_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram303_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram304_run (by decide +kernel)

private def box36653_2_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram303_right.bind (run row36653Orientation.signs 8 0x218682652165658461846453615365436582543153804380318082508150))).map Grid.toRows)
private def box36653_2_gram305_run0 : Option (Grid 11) := box36653_2_gram305_run0Rows.map Grid.ofRows
private theorem box36653_2_gram305_run0_eq : (box36653_2_gram303_right.bind (run row36653Orientation.signs 8 0x218682652165658461846453615365436582543153804380318082508150)) = box36653_2_gram305_run0 := by decide +kernel

private def box36653_2_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram305_run0.bind (run row36653Orientation.signs 7 0x2186826521656584618464536153))).map Grid.toRows)
private def box36653_2_gram305_run8 : Option (Grid 11) := box36653_2_gram305_run8Rows.map Grid.ofRows
private theorem box36653_2_gram305_run8_eq : (box36653_2_gram305_run0.bind (run row36653Orientation.signs 7 0x2186826521656584618464536153)) = box36653_2_gram305_run8 := by decide +kernel

private theorem box36653_2_gram305_run : box36653_2_gram303_right.bind (run row36653Orientation.signs 15 0x218682652165658461846453615365436582543153804380318082508150) = box36653_2_gram305_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x218682652165658461846453615365436582543153804380318082508150 box36653_2_gram305_run0_eq (box36653_2_gram305_run8_eq)

def box36653_2_gram305 : Tree 11 := .close 15 0x218682652165658461846453615365436582543153804380318082508150
private theorem box36653_2_gram305_checked : box36653_2_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram303_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram305_run (by decide +kernel)

def box36653_2_gram303 : Tree 11 := .split 6 0x53a8a3406120a052a2858250 0 8 (105126949014548) box36653_2_gram304 box36653_2_gram305
private theorem box36653_2_gram303_checked : box36653_2_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram301_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram303_run box36653_2_gram303_left_eq box36653_2_gram303_right_eq box36653_2_gram304_checked box36653_2_gram305_checked

def box36653_2_gram301 : Tree 11 := .split 9 0x53a8a38443804210405154a1a285a1858250 0 5 (156772880508141) box36653_2_gram302 box36653_2_gram303
private theorem box36653_2_gram301_checked : box36653_2_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram300_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram301_run box36653_2_gram301_left_eq box36653_2_gram301_right_eq box36653_2_gram302_checked box36653_2_gram303_checked

private def box36653_2_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram300_right.bind (run row36653Orientation.signs 8 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a05243804210a285a1854081538082508150))).map Grid.toRows)
private def box36653_2_gram306_run0 : Option (Grid 11) := box36653_2_gram306_run0Rows.map Grid.ofRows
private theorem box36653_2_gram306_run0_eq : (box36653_2_gram300_right.bind (run row36653Orientation.signs 8 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a05243804210a285a1854081538082508150)) = box36653_2_gram306_run0 := by decide +kernel

private def box36653_2_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram306_run0.bind (run row36653Orientation.signs 8 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a052))).map Grid.toRows)
private def box36653_2_gram306_run8 : Option (Grid 11) := box36653_2_gram306_run8Rows.map Grid.ofRows
private theorem box36653_2_gram306_run8_eq : (box36653_2_gram306_run0.bind (run row36653Orientation.signs 8 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a052)) = box36653_2_gram306_run8 := by decide +kernel

private def box36653_2_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram306_run8.bind (run row36653Orientation.signs 8 0x32414321438021503240321042863165618450836453658254a14081))).map Grid.toRows)
private def box36653_2_gram306_run16 : Option (Grid 11) := box36653_2_gram306_run16Rows.map Grid.ofRows
private theorem box36653_2_gram306_run16_eq : (box36653_2_gram306_run8.bind (run row36653Orientation.signs 8 0x32414321438021503240321042863165618450836453658254a14081)) = box36653_2_gram306_run16 := by decide +kernel

private def box36653_2_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram306_run16.bind (run row36653Orientation.signs 6 0x324143214380215032403210))).map Grid.toRows)
private def box36653_2_gram306_run24 : Option (Grid 11) := box36653_2_gram306_run24Rows.map Grid.ofRows
private theorem box36653_2_gram306_run24_eq : (box36653_2_gram306_run16.bind (run row36653Orientation.signs 6 0x324143214380215032403210)) = box36653_2_gram306_run24 := by decide +kernel

private theorem box36653_2_gram306_run : box36653_2_gram300_right.bind (run row36653Orientation.signs 30 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a05243804210a285a1854081538082508150) = box36653_2_gram306_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a05243804210a285a1854081538082508150 box36653_2_gram306_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a052 box36653_2_gram306_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x32414321438021503240321042863165618450836453658254a14081 box36653_2_gram306_run16_eq (box36653_2_gram306_run24_eq)))

def box36653_2_gram306 : Tree 11 := .close 30 0x32414321438021503240321042863165618450836453658254a140815380825081502150508353a8a340a05243804210a285a1854081538082508150
private theorem box36653_2_gram306_checked : box36653_2_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram300_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram306_run (by decide +kernel)

def box36653_2_gram300 : Tree 11 := .split 4 0xa083531031808150 5 8 (-66392500394355) box36653_2_gram301 box36653_2_gram306
private theorem box36653_2_gram300_checked : box36653_2_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram299_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram300_run box36653_2_gram300_left_eq box36653_2_gram300_right_eq box36653_2_gram301_checked box36653_2_gram306_checked

private def box36653_2_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram299_right.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320541053a8a38440514380541040833180))).map Grid.toRows)
private def box36653_2_gram307_run0 : Option (Grid 11) := box36653_2_gram307_run0Rows.map Grid.ofRows
private theorem box36653_2_gram307_run0_eq : (box36653_2_gram299_right.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320541053a8a38440514380541040833180)) = box36653_2_gram307_run0 := by decide +kernel

private def box36653_2_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram307_run0.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320))).map Grid.toRows)
private def box36653_2_gram307_run8 : Option (Grid 11) := box36653_2_gram307_run8Rows.map Grid.ofRows
private theorem box36653_2_gram307_run8_eq : (box36653_2_gram307_run0.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320)) = box36653_2_gram307_run8 := by decide +kernel

private def box36653_2_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram307_run8.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a354406365436052543143805340))).map Grid.toRows)
private def box36653_2_gram307_run16 : Option (Grid 11) := box36653_2_gram307_run16Rows.map Grid.ofRows
private theorem box36653_2_gram307_run16_eq : (box36653_2_gram307_run8.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a354406365436052543143805340)) = box36653_2_gram307_run16 := by decide +kernel

private def box36653_2_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram307_run16.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524380536065205410))).map Grid.toRows)
private def box36653_2_gram307_run24 : Option (Grid 11) := box36653_2_gram307_run24Rows.map Grid.ofRows
private theorem box36653_2_gram307_run24_eq : (box36653_2_gram307_run16.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524380536065205410)) = box36653_2_gram307_run24 := by decide +kernel

private def box36653_2_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram307_run24.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086))).map Grid.toRows)
private def box36653_2_gram307_run32 : Option (Grid 11) := box36653_2_gram307_run32Rows.map Grid.ofRows
private theorem box36653_2_gram307_run32_eq : (box36653_2_gram307_run24.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086)) = box36653_2_gram307_run32 := by decide +kernel

private def box36653_2_gram307_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram307_run32.bind (run row36653Orientation.signs 2 0x61536143))).map Grid.toRows)
private def box36653_2_gram307_run40 : Option (Grid 11) := box36653_2_gram307_run40Rows.map Grid.ofRows
private theorem box36653_2_gram307_run40_eq : (box36653_2_gram307_run32.bind (run row36653Orientation.signs 2 0x61536143)) = box36653_2_gram307_run40 := by decide +kernel

private theorem box36653_2_gram307_run : box36653_2_gram299_right.bind (run row36653Orientation.signs 42 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320541053a8a38440514380541040833180) = box36653_2_gram307_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320541053a8a38440514380541040833180 box36653_2_gram307_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320 box36653_2_gram307_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a354406365436052543143805340 box36653_2_gram307_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x6153614364803180536043608140652053a84086a3544063645360524380536065205410 box36653_2_gram307_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x6153614364803180536043608140652053a84086 box36653_2_gram307_run32_eq (box36653_2_gram307_run40_eq)))))

def box36653_2_gram307 : Tree 11 := .close 42 0x6153614364803180536043608140652053a84086a354406364536052438053606520541053a8a35440636543605254314380534053a8a354654340515431438053405320541053a8a38440514380541040833180
private theorem box36653_2_gram307_checked : box36653_2_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram299_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram307_run (by decide +kernel)

def box36653_2_gram299 : Tree 11 := .split 2 0x40512150 0 8 (118038431887946) box36653_2_gram300 box36653_2_gram307
private theorem box36653_2_gram299_checked : box36653_2_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram298_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram299_run box36653_2_gram299_left_eq box36653_2_gram299_right_eq box36653_2_gram300_checked box36653_2_gram307_checked

private def box36653_2_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram298_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram308_run0 : Option (Grid 11) := box36653_2_gram308_run0Rows.map Grid.ofRows
private theorem box36653_2_gram308_run0_eq : (box36653_2_gram298_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram308_run0 := by decide +kernel

private theorem box36653_2_gram308_run : box36653_2_gram298_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram308_run0 :=
  box36653_2_gram308_run0_eq

private def box36653_2_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram308_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram308_left : Option (Grid 11) := box36653_2_gram308_leftRows.map Grid.ofRows
private theorem box36653_2_gram308_left_eq : splitChild? row36653Orientation.signs box36653_2_gram308_run0 0 0 0 8 (118038431887946) false = box36653_2_gram308_left := by decide +kernel

private def box36653_2_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram308_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram308_right : Option (Grid 11) := box36653_2_gram308_rightRows.map Grid.ofRows
private theorem box36653_2_gram308_right_eq : splitChild? row36653Orientation.signs box36653_2_gram308_run0 0 0 0 8 (118038431887946) true = box36653_2_gram308_right := by decide +kernel

private theorem box36653_2_gram309_run : box36653_2_gram308_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram308_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram308_left

private def box36653_2_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram308_left 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram309_left : Option (Grid 11) := box36653_2_gram309_leftRows.map Grid.ofRows
private theorem box36653_2_gram309_left_eq : splitChild? row36653Orientation.signs box36653_2_gram308_left 0 0 5 8 (-66392500394355) false = box36653_2_gram309_left := by decide +kernel

private def box36653_2_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram308_left 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram309_right : Option (Grid 11) := box36653_2_gram309_rightRows.map Grid.ofRows
private theorem box36653_2_gram309_right_eq : splitChild? row36653Orientation.signs box36653_2_gram308_left 0 0 5 8 (-66392500394355) true = box36653_2_gram309_right := by decide +kernel

private theorem box36653_2_gram310_run : box36653_2_gram309_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram309_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram309_left

private def box36653_2_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram309_left 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram310_left : Option (Grid 11) := box36653_2_gram310_leftRows.map Grid.ofRows
private theorem box36653_2_gram310_left_eq : splitChild? row36653Orientation.signs box36653_2_gram309_left 0 0 0 5 (182595846254938) false = box36653_2_gram310_left := by decide +kernel

private def box36653_2_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram309_left 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram310_right : Option (Grid 11) := box36653_2_gram310_rightRows.map Grid.ofRows
private theorem box36653_2_gram310_right_eq : splitChild? row36653Orientation.signs box36653_2_gram309_left 0 0 0 5 (182595846254938) true = box36653_2_gram310_right := by decide +kernel

private def box36653_2_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram310_left.bind (run row36653Orientation.signs 8 0x5320612053a8a3846184648360324380421032104051318081502150))).map Grid.toRows)
private def box36653_2_gram311_run0 : Option (Grid 11) := box36653_2_gram311_run0Rows.map Grid.ofRows
private theorem box36653_2_gram311_run0_eq : (box36653_2_gram310_left.bind (run row36653Orientation.signs 8 0x5320612053a8a3846184648360324380421032104051318081502150)) = box36653_2_gram311_run0 := by decide +kernel

private def box36653_2_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram311_run0.bind (run row36653Orientation.signs 6 0x5320612053a8a38461846483))).map Grid.toRows)
private def box36653_2_gram311_run8 : Option (Grid 11) := box36653_2_gram311_run8Rows.map Grid.ofRows
private theorem box36653_2_gram311_run8_eq : (box36653_2_gram311_run0.bind (run row36653Orientation.signs 6 0x5320612053a8a38461846483)) = box36653_2_gram311_run8 := by decide +kernel

private theorem box36653_2_gram311_run : box36653_2_gram310_left.bind (run row36653Orientation.signs 14 0x5320612053a8a3846184648360324380421032104051318081502150) = box36653_2_gram311_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x5320612053a8a3846184648360324380421032104051318081502150 box36653_2_gram311_run0_eq (box36653_2_gram311_run8_eq)

private def box36653_2_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram311_run8 0 0 0 8 (105126949014548) false).map Grid.toRows)
private def box36653_2_gram311_left : Option (Grid 11) := box36653_2_gram311_leftRows.map Grid.ofRows
private theorem box36653_2_gram311_left_eq : splitChild? row36653Orientation.signs box36653_2_gram311_run8 0 0 0 8 (105126949014548) false = box36653_2_gram311_left := by decide +kernel

private def box36653_2_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram311_run8 0 0 0 8 (105126949014548) true).map Grid.toRows)
private def box36653_2_gram311_right : Option (Grid 11) := box36653_2_gram311_rightRows.map Grid.ofRows
private theorem box36653_2_gram311_right_eq : splitChild? row36653Orientation.signs box36653_2_gram311_run8 0 0 0 8 (105126949014548) true = box36653_2_gram311_right := by decide +kernel

private def box36653_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram311_left.bind (run row36653Orientation.signs 8 0x4032425140513241543143215480438032604286546365824081643153804380318082508150))).map Grid.toRows)
private def box36653_2_gram312_run0 : Option (Grid 11) := box36653_2_gram312_run0Rows.map Grid.ofRows
private theorem box36653_2_gram312_run0_eq : (box36653_2_gram311_left.bind (run row36653Orientation.signs 8 0x4032425140513241543143215480438032604286546365824081643153804380318082508150)) = box36653_2_gram312_run0 := by decide +kernel

private def box36653_2_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram312_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432154804380326042865463))).map Grid.toRows)
private def box36653_2_gram312_run8 : Option (Grid 11) := box36653_2_gram312_run8Rows.map Grid.ofRows
private theorem box36653_2_gram312_run8_eq : (box36653_2_gram312_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432154804380326042865463)) = box36653_2_gram312_run8 := by decide +kernel

private def box36653_2_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram312_run8.bind (run row36653Orientation.signs 3 0x403242514051))).map Grid.toRows)
private def box36653_2_gram312_run16 : Option (Grid 11) := box36653_2_gram312_run16Rows.map Grid.ofRows
private theorem box36653_2_gram312_run16_eq : (box36653_2_gram312_run8.bind (run row36653Orientation.signs 3 0x403242514051)) = box36653_2_gram312_run16 := by decide +kernel

private theorem box36653_2_gram312_run : box36653_2_gram311_left.bind (run row36653Orientation.signs 19 0x4032425140513241543143215480438032604286546365824081643153804380318082508150) = box36653_2_gram312_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4032425140513241543143215480438032604286546365824081643153804380318082508150 box36653_2_gram312_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40324251405132415431432154804380326042865463 box36653_2_gram312_run8_eq (box36653_2_gram312_run16_eq))

def box36653_2_gram312 : Tree 11 := .close 19 0x4032425140513241543143215480438032604286546365824081643153804380318082508150
private theorem box36653_2_gram312_checked : box36653_2_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram311_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram312_run (by decide +kernel)

private def box36653_2_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram311_right.bind (run row36653Orientation.signs 8 0x543143803150542053a84286a35464536582405154314231548053804380318082508150))).map Grid.toRows)
private def box36653_2_gram313_run0 : Option (Grid 11) := box36653_2_gram313_run0Rows.map Grid.ofRows
private theorem box36653_2_gram313_run0_eq : (box36653_2_gram311_right.bind (run row36653Orientation.signs 8 0x543143803150542053a84286a35464536582405154314231548053804380318082508150)) = box36653_2_gram313_run0 := by decide +kernel

private def box36653_2_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram313_run0.bind (run row36653Orientation.signs 8 0x543143803150542053a84286a354645365824051))).map Grid.toRows)
private def box36653_2_gram313_run8 : Option (Grid 11) := box36653_2_gram313_run8Rows.map Grid.ofRows
private theorem box36653_2_gram313_run8_eq : (box36653_2_gram313_run0.bind (run row36653Orientation.signs 8 0x543143803150542053a84286a354645365824051)) = box36653_2_gram313_run8 := by decide +kernel

private def box36653_2_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram313_run8.bind (run row36653Orientation.signs 2 0x54314380))).map Grid.toRows)
private def box36653_2_gram313_run16 : Option (Grid 11) := box36653_2_gram313_run16Rows.map Grid.ofRows
private theorem box36653_2_gram313_run16_eq : (box36653_2_gram313_run8.bind (run row36653Orientation.signs 2 0x54314380)) = box36653_2_gram313_run16 := by decide +kernel

private theorem box36653_2_gram313_run : box36653_2_gram311_right.bind (run row36653Orientation.signs 18 0x543143803150542053a84286a35464536582405154314231548053804380318082508150) = box36653_2_gram313_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x543143803150542053a84286a35464536582405154314231548053804380318082508150 box36653_2_gram313_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x543143803150542053a84286a354645365824051 box36653_2_gram313_run8_eq (box36653_2_gram313_run16_eq))

def box36653_2_gram313 : Tree 11 := .close 18 0x543143803150542053a84286a35464536582405154314231548053804380318082508150
private theorem box36653_2_gram313_checked : box36653_2_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram311_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram313_run (by decide +kernel)

def box36653_2_gram311 : Tree 11 := .split 14 0x5320612053a8a3846184648360324380421032104051318081502150 0 8 (105126949014548) box36653_2_gram312 box36653_2_gram313
private theorem box36653_2_gram311_checked : box36653_2_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram310_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram311_run box36653_2_gram311_left_eq box36653_2_gram311_right_eq box36653_2_gram312_checked box36653_2_gram313_checked

private def box36653_2_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram310_right.bind (run row36653Orientation.signs 7 0x6120603253203210318081502150))).map Grid.toRows)
private def box36653_2_gram314_run0 : Option (Grid 11) := box36653_2_gram314_run0Rows.map Grid.ofRows
private theorem box36653_2_gram314_run0_eq : (box36653_2_gram310_right.bind (run row36653Orientation.signs 7 0x6120603253203210318081502150)) = box36653_2_gram314_run0 := by decide +kernel

private theorem box36653_2_gram314_run : box36653_2_gram310_right.bind (run row36653Orientation.signs 7 0x6120603253203210318081502150) = box36653_2_gram314_run0 :=
  box36653_2_gram314_run0_eq

private def box36653_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram314_run0 0 0 0 8 (105126949014548) false).map Grid.toRows)
private def box36653_2_gram314_left : Option (Grid 11) := box36653_2_gram314_leftRows.map Grid.ofRows
private theorem box36653_2_gram314_left_eq : splitChild? row36653Orientation.signs box36653_2_gram314_run0 0 0 0 8 (105126949014548) false = box36653_2_gram314_left := by decide +kernel

private def box36653_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram314_run0 0 0 0 8 (105126949014548) true).map Grid.toRows)
private def box36653_2_gram314_right : Option (Grid 11) := box36653_2_gram314_rightRows.map Grid.ofRows
private theorem box36653_2_gram314_right_eq : splitChild? row36653Orientation.signs box36653_2_gram314_run0 0 0 0 8 (105126949014548) true = box36653_2_gram314_right := by decide +kernel

private def box36653_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram314_left.bind (run row36653Orientation.signs 8 0x8032824132414231432143804286405164315431548053a8a384618464834051548043803180825081504210))).map Grid.toRows)
private def box36653_2_gram315_run0 : Option (Grid 11) := box36653_2_gram315_run0Rows.map Grid.ofRows
private theorem box36653_2_gram315_run0_eq : (box36653_2_gram314_left.bind (run row36653Orientation.signs 8 0x8032824132414231432143804286405164315431548053a8a384618464834051548043803180825081504210)) = box36653_2_gram315_run0 := by decide +kernel

private def box36653_2_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram315_run0.bind (run row36653Orientation.signs 8 0x8032824132414231432143804286405164315431548053a8a3846184))).map Grid.toRows)
private def box36653_2_gram315_run8 : Option (Grid 11) := box36653_2_gram315_run8Rows.map Grid.ofRows
private theorem box36653_2_gram315_run8_eq : (box36653_2_gram315_run0.bind (run row36653Orientation.signs 8 0x8032824132414231432143804286405164315431548053a8a3846184)) = box36653_2_gram315_run8 := by decide +kernel

private def box36653_2_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram315_run8.bind (run row36653Orientation.signs 6 0x803282413241423143214380))).map Grid.toRows)
private def box36653_2_gram315_run16 : Option (Grid 11) := box36653_2_gram315_run16Rows.map Grid.ofRows
private theorem box36653_2_gram315_run16_eq : (box36653_2_gram315_run8.bind (run row36653Orientation.signs 6 0x803282413241423143214380)) = box36653_2_gram315_run16 := by decide +kernel

private theorem box36653_2_gram315_run : box36653_2_gram314_left.bind (run row36653Orientation.signs 22 0x8032824132414231432143804286405164315431548053a8a384618464834051548043803180825081504210) = box36653_2_gram315_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x8032824132414231432143804286405164315431548053a8a384618464834051548043803180825081504210 box36653_2_gram315_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x8032824132414231432143804286405164315431548053a8a3846184 box36653_2_gram315_run8_eq (box36653_2_gram315_run16_eq))

def box36653_2_gram315 : Tree 11 := .close 22 0x8032824132414231432143804286405164315431548053a8a384618464834051548043803180825081504210
private theorem box36653_2_gram315_checked : box36653_2_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram314_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram315_run (by decide +kernel)

private def box36653_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram314_right.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153805320321053a842866184a35464535431548053804380318082508150))).map Grid.toRows)
private def box36653_2_gram316_run0 : Option (Grid 11) := box36653_2_gram316_run0Rows.map Grid.ofRows
private theorem box36653_2_gram316_run0_eq : (box36653_2_gram314_right.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153805320321053a842866184a35464535431548053804380318082508150)) = box36653_2_gram316_run0 := by decide +kernel

private def box36653_2_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram316_run0.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153805320321053a842866184a354))).map Grid.toRows)
private def box36653_2_gram316_run8 : Option (Grid 11) := box36653_2_gram316_run8Rows.map Grid.ofRows
private theorem box36653_2_gram316_run8_eq : (box36653_2_gram316_run0.bind (run row36653Orientation.signs 8 0x4086605240524251405165316431543153805320321053a842866184a354)) = box36653_2_gram316_run8 := by decide +kernel

private def box36653_2_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram316_run8.bind (run row36653Orientation.signs 7 0x4086605240524251405165316431))).map Grid.toRows)
private def box36653_2_gram316_run16 : Option (Grid 11) := box36653_2_gram316_run16Rows.map Grid.ofRows
private theorem box36653_2_gram316_run16_eq : (box36653_2_gram316_run8.bind (run row36653Orientation.signs 7 0x4086605240524251405165316431)) = box36653_2_gram316_run16 := by decide +kernel

private theorem box36653_2_gram316_run : box36653_2_gram314_right.bind (run row36653Orientation.signs 23 0x4086605240524251405165316431543153805320321053a842866184a35464535431548053804380318082508150) = box36653_2_gram316_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x4086605240524251405165316431543153805320321053a842866184a35464535431548053804380318082508150 box36653_2_gram316_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x4086605240524251405165316431543153805320321053a842866184a354 box36653_2_gram316_run8_eq (box36653_2_gram316_run16_eq))

def box36653_2_gram316 : Tree 11 := .close 23 0x4086605240524251405165316431543153805320321053a842866184a35464535431548053804380318082508150
private theorem box36653_2_gram316_checked : box36653_2_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram314_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram316_run (by decide +kernel)

def box36653_2_gram314 : Tree 11 := .split 7 0x6120603253203210318081502150 0 8 (105126949014548) box36653_2_gram315 box36653_2_gram316
private theorem box36653_2_gram314_checked : box36653_2_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram310_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram314_run box36653_2_gram314_left_eq box36653_2_gram314_right_eq box36653_2_gram315_checked box36653_2_gram316_checked

def box36653_2_gram310 : Tree 11 := .split 0 0x0 0 5 (182595846254938) box36653_2_gram311 box36653_2_gram314
private theorem box36653_2_gram310_checked : box36653_2_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram309_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram310_run box36653_2_gram310_left_eq box36653_2_gram310_right_eq box36653_2_gram311_checked box36653_2_gram314_checked

private def box36653_2_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram309_right.bind (run row36653Orientation.signs 6 0x53a8a3844380531031808150))).map Grid.toRows)
private def box36653_2_gram317_run0 : Option (Grid 11) := box36653_2_gram317_run0Rows.map Grid.ofRows
private theorem box36653_2_gram317_run0_eq : (box36653_2_gram309_right.bind (run row36653Orientation.signs 6 0x53a8a3844380531031808150)) = box36653_2_gram317_run0 := by decide +kernel

private theorem box36653_2_gram317_run : box36653_2_gram309_right.bind (run row36653Orientation.signs 6 0x53a8a3844380531031808150) = box36653_2_gram317_run0 :=
  box36653_2_gram317_run0_eq

private def box36653_2_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram317_run0 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram317_left : Option (Grid 11) := box36653_2_gram317_leftRows.map Grid.ofRows
private theorem box36653_2_gram317_left_eq : splitChild? row36653Orientation.signs box36653_2_gram317_run0 0 0 0 5 (182595846254938) false = box36653_2_gram317_left := by decide +kernel

private def box36653_2_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram317_run0 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram317_right : Option (Grid 11) := box36653_2_gram317_rightRows.map Grid.ofRows
private theorem box36653_2_gram317_right_eq : splitChild? row36653Orientation.signs box36653_2_gram317_run0 0 0 0 5 (182595846254938) true = box36653_2_gram317_right := by decide +kernel

private def box36653_2_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram317_left.bind (run row36653Orientation.signs 8 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_2_gram318_run0 : Option (Grid 11) := box36653_2_gram318_run0Rows.map Grid.ofRows
private theorem box36653_2_gram318_run0_eq : (box36653_2_gram317_left.bind (run row36653Orientation.signs 8 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210a1856582408153803180825081502150)) = box36653_2_gram318_run0 := by decide +kernel

private def box36653_2_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram318_run0.bind (run row36653Orientation.signs 8 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210))).map Grid.toRows)
private def box36653_2_gram318_run8 : Option (Grid 11) := box36653_2_gram318_run8Rows.map Grid.ofRows
private theorem box36653_2_gram318_run8_eq : (box36653_2_gram318_run0.bind (run row36653Orientation.signs 8 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210)) = box36653_2_gram318_run8 := by decide +kernel

private def box36653_2_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram318_run8.bind (run row36653Orientation.signs 8 0x43213210428631656184645365828241423132606120))).map Grid.toRows)
private def box36653_2_gram318_run16 : Option (Grid 11) := box36653_2_gram318_run16Rows.map Grid.ofRows
private theorem box36653_2_gram318_run16_eq : (box36653_2_gram318_run8.bind (run row36653Orientation.signs 8 0x43213210428631656184645365828241423132606120)) = box36653_2_gram318_run16 := by decide +kernel

private def box36653_2_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram318_run16.bind (run row36653Orientation.signs 3 0x432132104286))).map Grid.toRows)
private def box36653_2_gram318_run24 : Option (Grid 11) := box36653_2_gram318_run24Rows.map Grid.ofRows
private theorem box36653_2_gram318_run24_eq : (box36653_2_gram318_run16.bind (run row36653Orientation.signs 3 0x432132104286)) = box36653_2_gram318_run24 := by decide +kernel

private theorem box36653_2_gram318_run : box36653_2_gram317_left.bind (run row36653Orientation.signs 27 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210a1856582408153803180825081502150) = box36653_2_gram318_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210a1856582408153803180825081502150 box36653_2_gram318_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210 box36653_2_gram318_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x43213210428631656184645365828241423132606120 box36653_2_gram318_run16_eq (box36653_2_gram318_run24_eq)))

def box36653_2_gram318 : Tree 11 := .close 27 0x4321321042863165618464536582824142313260612053a84286a3846453605254a143804210a1856582408153803180825081502150
private theorem box36653_2_gram318_checked : box36653_2_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram317_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram318_run (by decide +kernel)

private def box36653_2_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram317_right.bind (run row36653Orientation.signs 7 0x54a143804210a185408181502150))).map Grid.toRows)
private def box36653_2_gram319_run0 : Option (Grid 11) := box36653_2_gram319_run0Rows.map Grid.ofRows
private theorem box36653_2_gram319_run0_eq : (box36653_2_gram317_right.bind (run row36653Orientation.signs 7 0x54a143804210a185408181502150)) = box36653_2_gram319_run0 := by decide +kernel

private theorem box36653_2_gram319_run : box36653_2_gram317_right.bind (run row36653Orientation.signs 7 0x54a143804210a185408181502150) = box36653_2_gram319_run0 :=
  box36653_2_gram319_run0_eq

private def box36653_2_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram319_run0 0 0 5 8 (-53481017520957) false).map Grid.toRows)
private def box36653_2_gram319_left : Option (Grid 11) := box36653_2_gram319_leftRows.map Grid.ofRows
private theorem box36653_2_gram319_left_eq : splitChild? row36653Orientation.signs box36653_2_gram319_run0 0 0 5 8 (-53481017520957) false = box36653_2_gram319_left := by decide +kernel

private def box36653_2_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram319_run0 0 0 5 8 (-53481017520957) true).map Grid.toRows)
private def box36653_2_gram319_right : Option (Grid 11) := box36653_2_gram319_rightRows.map Grid.ofRows
private theorem box36653_2_gram319_right_eq : splitChild? row36653Orientation.signs box36653_2_gram319_run0 0 0 5 8 (-53481017520957) true = box36653_2_gram319_right := by decide +kernel

private def box36653_2_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram319_left.bind (run row36653Orientation.signs 8 0x42866453a05254a153a8a285a185658253808250))).map Grid.toRows)
private def box36653_2_gram320_run0 : Option (Grid 11) := box36653_2_gram320_run0Rows.map Grid.ofRows
private theorem box36653_2_gram320_run0_eq : (box36653_2_gram319_left.bind (run row36653Orientation.signs 8 0x42866453a05254a153a8a285a185658253808250)) = box36653_2_gram320_run0 := by decide +kernel

private def box36653_2_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram320_run0.bind (run row36653Orientation.signs 2 0x42866453))).map Grid.toRows)
private def box36653_2_gram320_run8 : Option (Grid 11) := box36653_2_gram320_run8Rows.map Grid.ofRows
private theorem box36653_2_gram320_run8_eq : (box36653_2_gram320_run0.bind (run row36653Orientation.signs 2 0x42866453)) = box36653_2_gram320_run8 := by decide +kernel

private theorem box36653_2_gram320_run : box36653_2_gram319_left.bind (run row36653Orientation.signs 10 0x42866453a05254a153a8a285a185658253808250) = box36653_2_gram320_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x42866453a05254a153a8a285a185658253808250 box36653_2_gram320_run0_eq (box36653_2_gram320_run8_eq)

private def box36653_2_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram320_run8 0 0 0 8 (105126949014548) false).map Grid.toRows)
private def box36653_2_gram320_left : Option (Grid 11) := box36653_2_gram320_leftRows.map Grid.ofRows
private theorem box36653_2_gram320_left_eq : splitChild? row36653Orientation.signs box36653_2_gram320_run8 0 0 0 8 (105126949014548) false = box36653_2_gram320_left := by decide +kernel

private def box36653_2_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram320_run8 0 0 0 8 (105126949014548) true).map Grid.toRows)
private def box36653_2_gram320_right : Option (Grid 11) := box36653_2_gram320_rightRows.map Grid.ofRows
private theorem box36653_2_gram320_right_eq : splitChild? row36653Orientation.signs box36653_2_gram320_run8 0 0 0 8 (105126949014548) true = box36653_2_gram320_right := by decide +kernel

private def box36653_2_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram320_left.bind (run row36653Orientation.signs 8 0x421040a64286a685a08560856453a64365824081824142314380318082508150))).map Grid.toRows)
private def box36653_2_gram321_run0 : Option (Grid 11) := box36653_2_gram321_run0Rows.map Grid.ofRows
private theorem box36653_2_gram321_run0_eq : (box36653_2_gram320_left.bind (run row36653Orientation.signs 8 0x421040a64286a685a08560856453a64365824081824142314380318082508150)) = box36653_2_gram321_run0 := by decide +kernel

private def box36653_2_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram321_run0.bind (run row36653Orientation.signs 8 0x421040a64286a685a08560856453a643))).map Grid.toRows)
private def box36653_2_gram321_run8 : Option (Grid 11) := box36653_2_gram321_run8Rows.map Grid.ofRows
private theorem box36653_2_gram321_run8_eq : (box36653_2_gram321_run0.bind (run row36653Orientation.signs 8 0x421040a64286a685a08560856453a643)) = box36653_2_gram321_run8 := by decide +kernel

private theorem box36653_2_gram321_run : box36653_2_gram320_left.bind (run row36653Orientation.signs 16 0x421040a64286a685a08560856453a64365824081824142314380318082508150) = box36653_2_gram321_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x421040a64286a685a08560856453a64365824081824142314380318082508150 box36653_2_gram321_run0_eq (box36653_2_gram321_run8_eq)

def box36653_2_gram321 : Tree 11 := .close 16 0x421040a64286a685a08560856453a64365824081824142314380318082508150
private theorem box36653_2_gram321_checked : box36653_2_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram320_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram321_run (by decide +kernel)

private def box36653_2_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram320_right.bind (run row36653Orientation.signs 8 0x865454636453654365828241543142314380318082508150))).map Grid.toRows)
private def box36653_2_gram322_run0 : Option (Grid 11) := box36653_2_gram322_run0Rows.map Grid.ofRows
private theorem box36653_2_gram322_run0_eq : (box36653_2_gram320_right.bind (run row36653Orientation.signs 8 0x865454636453654365828241543142314380318082508150)) = box36653_2_gram322_run0 := by decide +kernel

private def box36653_2_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram322_run0.bind (run row36653Orientation.signs 4 0x8654546364536543))).map Grid.toRows)
private def box36653_2_gram322_run8 : Option (Grid 11) := box36653_2_gram322_run8Rows.map Grid.ofRows
private theorem box36653_2_gram322_run8_eq : (box36653_2_gram322_run0.bind (run row36653Orientation.signs 4 0x8654546364536543)) = box36653_2_gram322_run8 := by decide +kernel

private theorem box36653_2_gram322_run : box36653_2_gram320_right.bind (run row36653Orientation.signs 12 0x865454636453654365828241543142314380318082508150) = box36653_2_gram322_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x865454636453654365828241543142314380318082508150 box36653_2_gram322_run0_eq (box36653_2_gram322_run8_eq)

def box36653_2_gram322 : Tree 11 := .close 12 0x865454636453654365828241543142314380318082508150
private theorem box36653_2_gram322_checked : box36653_2_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram320_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram322_run (by decide +kernel)

def box36653_2_gram320 : Tree 11 := .split 10 0x42866453a05254a153a8a285a185658253808250 0 8 (105126949014548) box36653_2_gram321 box36653_2_gram322
private theorem box36653_2_gram320_checked : box36653_2_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram319_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram320_run box36653_2_gram320_left_eq box36653_2_gram320_right_eq box36653_2_gram321_checked box36653_2_gram322_checked

private def box36653_2_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram319_right.bind (run row36653Orientation.signs 8 0x21a4a152a142a241423143804286a285a1856453658240815380318082508150))).map Grid.toRows)
private def box36653_2_gram323_run0 : Option (Grid 11) := box36653_2_gram323_run0Rows.map Grid.ofRows
private theorem box36653_2_gram323_run0_eq : (box36653_2_gram319_right.bind (run row36653Orientation.signs 8 0x21a4a152a142a241423143804286a285a1856453658240815380318082508150)) = box36653_2_gram323_run0 := by decide +kernel

private def box36653_2_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram323_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a241423143804286a285))).map Grid.toRows)
private def box36653_2_gram323_run8 : Option (Grid 11) := box36653_2_gram323_run8Rows.map Grid.ofRows
private theorem box36653_2_gram323_run8_eq : (box36653_2_gram323_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a241423143804286a285)) = box36653_2_gram323_run8 := by decide +kernel

private theorem box36653_2_gram323_run : box36653_2_gram319_right.bind (run row36653Orientation.signs 16 0x21a4a152a142a241423143804286a285a1856453658240815380318082508150) = box36653_2_gram323_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x21a4a152a142a241423143804286a285a1856453658240815380318082508150 box36653_2_gram323_run0_eq (box36653_2_gram323_run8_eq)

def box36653_2_gram323 : Tree 11 := .close 16 0x21a4a152a142a241423143804286a285a1856453658240815380318082508150
private theorem box36653_2_gram323_checked : box36653_2_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram319_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram323_run (by decide +kernel)

def box36653_2_gram319 : Tree 11 := .split 7 0x54a143804210a185408181502150 5 8 (-53481017520957) box36653_2_gram320 box36653_2_gram323
private theorem box36653_2_gram319_checked : box36653_2_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram317_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram319_run box36653_2_gram319_left_eq box36653_2_gram319_right_eq box36653_2_gram320_checked box36653_2_gram323_checked

def box36653_2_gram317 : Tree 11 := .split 6 0x53a8a3844380531031808150 0 5 (182595846254938) box36653_2_gram318 box36653_2_gram319
private theorem box36653_2_gram317_checked : box36653_2_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram309_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram317_run box36653_2_gram317_left_eq box36653_2_gram317_right_eq box36653_2_gram318_checked box36653_2_gram319_checked

def box36653_2_gram309 : Tree 11 := .split 0 0x0 5 8 (-66392500394355) box36653_2_gram310 box36653_2_gram317
private theorem box36653_2_gram309_checked : box36653_2_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram308_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram309_run box36653_2_gram309_left_eq box36653_2_gram309_right_eq box36653_2_gram310_checked box36653_2_gram317_checked

private def box36653_2_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram308_right.bind (run row36653Orientation.signs 8 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a38440514380326054103210608340833180))).map Grid.toRows)
private def box36653_2_gram324_run0 : Option (Grid 11) := box36653_2_gram324_run0Rows.map Grid.ofRows
private theorem box36653_2_gram324_run0_eq : (box36653_2_gram308_right.bind (run row36653Orientation.signs 8 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a38440514380326054103210608340833180)) = box36653_2_gram324_run0 := by decide +kernel

private def box36653_2_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram324_run0.bind (run row36653Orientation.signs 8 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a384))).map Grid.toRows)
private def box36653_2_gram324_run8 : Option (Grid 11) := box36653_2_gram324_run8Rows.map Grid.ofRows
private theorem box36653_2_gram324_run8_eq : (box36653_2_gram324_run0.bind (run row36653Orientation.signs 8 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a384)) = box36653_2_gram324_run8 := by decide +kernel

private def box36653_2_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram324_run8.bind (run row36653Orientation.signs 8 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8))).map Grid.toRows)
private def box36653_2_gram324_run16 : Option (Grid 11) := box36653_2_gram324_run16Rows.map Grid.ofRows
private theorem box36653_2_gram324_run16_eq : (box36653_2_gram324_run8.bind (run row36653Orientation.signs 8 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8)) = box36653_2_gram324_run16 := by decide +kernel

private def box36653_2_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram324_run16.bind (run row36653Orientation.signs 8 0x6540643065205410408660845463406364536052405143805360652054104063654360524051543143806520))).map Grid.toRows)
private def box36653_2_gram324_run24 : Option (Grid 11) := box36653_2_gram324_run24Rows.map Grid.ofRows
private theorem box36653_2_gram324_run24_eq : (box36653_2_gram324_run16.bind (run row36653Orientation.signs 8 0x6540643065205410408660845463406364536052405143805360652054104063654360524051543143806520)) = box36653_2_gram324_run24 := by decide +kernel

private def box36653_2_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram324_run24.bind (run row36653Orientation.signs 8 0x65406430652054104086608454634063645360524051438053606520))).map Grid.toRows)
private def box36653_2_gram324_run32 : Option (Grid 11) := box36653_2_gram324_run32Rows.map Grid.ofRows
private theorem box36653_2_gram324_run32_eq : (box36653_2_gram324_run24.bind (run row36653Orientation.signs 8 0x65406430652054104086608454634063645360524051438053606520)) = box36653_2_gram324_run32 := by decide +kernel

private def box36653_2_gram324_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram324_run32.bind (run row36653Orientation.signs 6 0x654064306520541040866084))).map Grid.toRows)
private def box36653_2_gram324_run40 : Option (Grid 11) := box36653_2_gram324_run40Rows.map Grid.ofRows
private theorem box36653_2_gram324_run40_eq : (box36653_2_gram324_run32.bind (run row36653Orientation.signs 6 0x654064306520541040866084)) = box36653_2_gram324_run40 := by decide +kernel

private theorem box36653_2_gram324_run : box36653_2_gram308_right.bind (run row36653Orientation.signs 46 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a38440514380326054103210608340833180) = box36653_2_gram324_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a38440514380326054103210608340833180 box36653_2_gram324_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a384 box36653_2_gram324_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8 box36653_2_gram324_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x6540643065205410408660845463406364536052405143805360652054104063654360524051543143806520 box36653_2_gram324_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x65406430652054104086608454634063645360524051438053606520 box36653_2_gram324_run32_eq (box36653_2_gram324_run40_eq)))))

def box36653_2_gram324 : Tree 11 := .close 46 0x654064306520541040866084546340636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a3846543405154314380532053a8a38440514380326054103210608340833180
private theorem box36653_2_gram324_checked : box36653_2_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram308_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram324_run (by decide +kernel)

def box36653_2_gram308 : Tree 11 := .split 1 0x2150 0 8 (118038431887946) box36653_2_gram309 box36653_2_gram324
private theorem box36653_2_gram308_checked : box36653_2_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram298_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram308_run box36653_2_gram308_left_eq box36653_2_gram308_right_eq box36653_2_gram309_checked box36653_2_gram324_checked

def box36653_2_gram298 : Tree 11 := .split 0 0x0 0 5 (169684363381540) box36653_2_gram299 box36653_2_gram308
private theorem box36653_2_gram298_checked : box36653_2_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram297_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram298_run box36653_2_gram298_left_eq box36653_2_gram298_right_eq box36653_2_gram299_checked box36653_2_gram308_checked

private def box36653_2_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram297_right.bind (run row36653Orientation.signs 4 0x43808140405154a8))).map Grid.toRows)
private def box36653_2_gram325_run0 : Option (Grid 11) := box36653_2_gram325_run0Rows.map Grid.ofRows
private theorem box36653_2_gram325_run0_eq : (box36653_2_gram297_right.bind (run row36653Orientation.signs 4 0x43808140405154a8)) = box36653_2_gram325_run0 := by decide +kernel

private theorem box36653_2_gram325_run : box36653_2_gram297_right.bind (run row36653Orientation.signs 4 0x43808140405154a8) = box36653_2_gram325_run0 :=
  box36653_2_gram325_run0_eq

private def box36653_2_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram325_run0 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram325_left : Option (Grid 11) := box36653_2_gram325_leftRows.map Grid.ofRows
private theorem box36653_2_gram325_left_eq : splitChild? row36653Orientation.signs box36653_2_gram325_run0 0 0 0 5 (169684363381540) false = box36653_2_gram325_left := by decide +kernel

private def box36653_2_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram325_run0 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram325_right : Option (Grid 11) := box36653_2_gram325_rightRows.map Grid.ofRows
private theorem box36653_2_gram325_right_eq : splitChild? row36653Orientation.signs box36653_2_gram325_run0 0 0 0 5 (169684363381540) true = box36653_2_gram325_right := by decide +kernel

private def box36653_2_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram325_left.bind (run row36653Orientation.signs 8 0xa083a340a083a340a083a052605254a14380a285a1854051825081502150))).map Grid.toRows)
private def box36653_2_gram326_run0 : Option (Grid 11) := box36653_2_gram326_run0Rows.map Grid.ofRows
private theorem box36653_2_gram326_run0_eq : (box36653_2_gram325_left.bind (run row36653Orientation.signs 8 0xa083a340a083a340a083a052605254a14380a285a1854051825081502150)) = box36653_2_gram326_run0 := by decide +kernel

private def box36653_2_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram326_run0.bind (run row36653Orientation.signs 7 0xa083a340a083a340a083a0526052))).map Grid.toRows)
private def box36653_2_gram326_run8 : Option (Grid 11) := box36653_2_gram326_run8Rows.map Grid.ofRows
private theorem box36653_2_gram326_run8_eq : (box36653_2_gram326_run0.bind (run row36653Orientation.signs 7 0xa083a340a083a340a083a0526052)) = box36653_2_gram326_run8 := by decide +kernel

private theorem box36653_2_gram326_run : box36653_2_gram325_left.bind (run row36653Orientation.signs 15 0xa083a340a083a340a083a052605254a14380a285a1854051825081502150) = box36653_2_gram326_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa083a340a083a340a083a052605254a14380a285a1854051825081502150 box36653_2_gram326_run0_eq (box36653_2_gram326_run8_eq)

private def box36653_2_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram326_run8 0 0 5 8 (-14746568900761) false).map Grid.toRows)
private def box36653_2_gram326_left : Option (Grid 11) := box36653_2_gram326_leftRows.map Grid.ofRows
private theorem box36653_2_gram326_left_eq : splitChild? row36653Orientation.signs box36653_2_gram326_run8 0 0 5 8 (-14746568900761) false = box36653_2_gram326_left := by decide +kernel

private def box36653_2_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram326_run8 0 0 5 8 (-14746568900761) true).map Grid.toRows)
private def box36653_2_gram326_right : Option (Grid 11) := box36653_2_gram326_rightRows.map Grid.ofRows
private theorem box36653_2_gram326_right_eq : splitChild? row36653Orientation.signs box36653_2_gram326_run8 0 0 5 8 (-14746568900761) true = box36653_2_gram326_right := by decide +kernel

private def box36653_2_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram326_left.bind (run row36653Orientation.signs 8 0x53a8a340532040513260a05254a1a285a1858250))).map Grid.toRows)
private def box36653_2_gram327_run0 : Option (Grid 11) := box36653_2_gram327_run0Rows.map Grid.ofRows
private theorem box36653_2_gram327_run0_eq : (box36653_2_gram326_left.bind (run row36653Orientation.signs 8 0x53a8a340532040513260a05254a1a285a1858250)) = box36653_2_gram327_run0 := by decide +kernel

private def box36653_2_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram327_run0.bind (run row36653Orientation.signs 2 0x53a8a340))).map Grid.toRows)
private def box36653_2_gram327_run8 : Option (Grid 11) := box36653_2_gram327_run8Rows.map Grid.ofRows
private theorem box36653_2_gram327_run8_eq : (box36653_2_gram327_run0.bind (run row36653Orientation.signs 2 0x53a8a340)) = box36653_2_gram327_run8 := by decide +kernel

private theorem box36653_2_gram327_run : box36653_2_gram326_left.bind (run row36653Orientation.signs 10 0x53a8a340532040513260a05254a1a285a1858250) = box36653_2_gram327_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a340532040513260a05254a1a285a1858250 box36653_2_gram327_run0_eq (box36653_2_gram327_run8_eq)

private def box36653_2_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram327_run8 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram327_left : Option (Grid 11) := box36653_2_gram327_leftRows.map Grid.ofRows
private theorem box36653_2_gram327_left_eq : splitChild? row36653Orientation.signs box36653_2_gram327_run8 0 0 0 8 (118038431887946) false = box36653_2_gram327_left := by decide +kernel

private def box36653_2_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram327_run8 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram327_right : Option (Grid 11) := box36653_2_gram327_rightRows.map Grid.ofRows
private theorem box36653_2_gram327_right_eq : splitChild? row36653Orientation.signs box36653_2_gram327_run8 0 0 0 8 (118038431887946) true = box36653_2_gram327_right := by decide +kernel

private def box36653_2_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram327_left.bind (run row36653Orientation.signs 8 0x3241324042868265658464536543658242515341543154804380318082508150))).map Grid.toRows)
private def box36653_2_gram328_run0 : Option (Grid 11) := box36653_2_gram328_run0Rows.map Grid.ofRows
private theorem box36653_2_gram328_run0_eq : (box36653_2_gram327_left.bind (run row36653Orientation.signs 8 0x3241324042868265658464536543658242515341543154804380318082508150)) = box36653_2_gram328_run0 := by decide +kernel

private def box36653_2_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram328_run0.bind (run row36653Orientation.signs 8 0x32413240428682656584645365436582))).map Grid.toRows)
private def box36653_2_gram328_run8 : Option (Grid 11) := box36653_2_gram328_run8Rows.map Grid.ofRows
private theorem box36653_2_gram328_run8_eq : (box36653_2_gram328_run0.bind (run row36653Orientation.signs 8 0x32413240428682656584645365436582)) = box36653_2_gram328_run8 := by decide +kernel

private theorem box36653_2_gram328_run : box36653_2_gram327_left.bind (run row36653Orientation.signs 16 0x3241324042868265658464536543658242515341543154804380318082508150) = box36653_2_gram328_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x3241324042868265658464536543658242515341543154804380318082508150 box36653_2_gram328_run0_eq (box36653_2_gram328_run8_eq)

def box36653_2_gram328 : Tree 11 := .close 16 0x3241324042868265658464536543658242515341543154804380318082508150
private theorem box36653_2_gram328_checked : box36653_2_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram327_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram328_run (by decide +kernel)

private def box36653_2_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram327_right.bind (run row36653Orientation.signs 8 0x4321438032404210428682656584408364536582534154314380318082508150))).map Grid.toRows)
private def box36653_2_gram329_run0 : Option (Grid 11) := box36653_2_gram329_run0Rows.map Grid.ofRows
private theorem box36653_2_gram329_run0_eq : (box36653_2_gram327_right.bind (run row36653Orientation.signs 8 0x4321438032404210428682656584408364536582534154314380318082508150)) = box36653_2_gram329_run0 := by decide +kernel

private def box36653_2_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram329_run0.bind (run row36653Orientation.signs 8 0x43214380324042104286826565844083))).map Grid.toRows)
private def box36653_2_gram329_run8 : Option (Grid 11) := box36653_2_gram329_run8Rows.map Grid.ofRows
private theorem box36653_2_gram329_run8_eq : (box36653_2_gram329_run0.bind (run row36653Orientation.signs 8 0x43214380324042104286826565844083)) = box36653_2_gram329_run8 := by decide +kernel

private theorem box36653_2_gram329_run : box36653_2_gram327_right.bind (run row36653Orientation.signs 16 0x4321438032404210428682656584408364536582534154314380318082508150) = box36653_2_gram329_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4321438032404210428682656584408364536582534154314380318082508150 box36653_2_gram329_run0_eq (box36653_2_gram329_run8_eq)

def box36653_2_gram329 : Tree 11 := .close 16 0x4321438032404210428682656584408364536582534154314380318082508150
private theorem box36653_2_gram329_checked : box36653_2_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram327_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram329_run (by decide +kernel)

def box36653_2_gram327 : Tree 11 := .split 10 0x53a8a340532040513260a05254a1a285a1858250 0 8 (118038431887946) box36653_2_gram328 box36653_2_gram329
private theorem box36653_2_gram327_checked : box36653_2_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram326_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram327_run box36653_2_gram327_left_eq box36653_2_gram327_right_eq box36653_2_gram328_checked box36653_2_gram329_checked

private def box36653_2_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram326_right.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a882a5a185658240515480318082508150))).map Grid.toRows)
private def box36653_2_gram330_run0 : Option (Grid 11) := box36653_2_gram330_run0Rows.map Grid.ofRows
private theorem box36653_2_gram330_run0_eq : (box36653_2_gram326_right.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a882a5a185658240515480318082508150)) = box36653_2_gram330_run0 := by decide +kernel

private def box36653_2_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram330_run0.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a8))).map Grid.toRows)
private def box36653_2_gram330_run8 : Option (Grid 11) := box36653_2_gram330_run8Rows.map Grid.ofRows
private theorem box36653_2_gram330_run8_eq : (box36653_2_gram330_run0.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a8)) = box36653_2_gram330_run8 := by decide +kernel

private def box36653_2_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram330_run8.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1))).map Grid.toRows)
private def box36653_2_gram330_run16 : Option (Grid 11) := box36653_2_gram330_run16Rows.map Grid.ofRows
private theorem box36653_2_gram330_run16_eq : (box36653_2_gram330_run8.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1)) = box36653_2_gram330_run16 := by decide +kernel

private def box36653_2_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram330_run16.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120))).map Grid.toRows)
private def box36653_2_gram330_run24 : Option (Grid 11) := box36653_2_gram330_run24Rows.map Grid.ofRows
private theorem box36653_2_gram330_run24_eq : (box36653_2_gram330_run16.bind (run row36653Orientation.signs 8 0x216521a46584a18461848164546342636432613243805340324065206120)) = box36653_2_gram330_run24 := by decide +kernel

private def box36653_2_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram330_run24.bind (run row36653Orientation.signs 7 0x216521a46584a184618481645463))).map Grid.toRows)
private def box36653_2_gram330_run32 : Option (Grid 11) := box36653_2_gram330_run32Rows.map Grid.ofRows
private theorem box36653_2_gram330_run32_eq : (box36653_2_gram330_run24.bind (run row36653Orientation.signs 7 0x216521a46584a184618481645463)) = box36653_2_gram330_run32 := by decide +kernel

private theorem box36653_2_gram330_run : box36653_2_gram326_right.bind (run row36653Orientation.signs 39 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a882a5a185658240515480318082508150) = box36653_2_gram330_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a882a5a185658240515480318082508150 box36653_2_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a8 box36653_2_gram330_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1 box36653_2_gram330_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x216521a46584a18461848164546342636432613243805340324065206120 box36653_2_gram330_run24_eq (box36653_2_gram330_run32_eq))))

def box36653_2_gram330 : Tree 11 := .close 39 0x216521a46584a18461848164546342636432613243805340324065206120541042104286438561846043605254a1405164a0538043803260531054a853a882a5a185658240515480318082508150
private theorem box36653_2_gram330_checked : box36653_2_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram326_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram330_run (by decide +kernel)

def box36653_2_gram326 : Tree 11 := .split 15 0xa083a340a083a340a083a052605254a14380a285a1854051825081502150 5 8 (-14746568900761) box36653_2_gram327 box36653_2_gram330
private theorem box36653_2_gram326_checked : box36653_2_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram325_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram326_run box36653_2_gram326_left_eq box36653_2_gram326_right_eq box36653_2_gram327_checked box36653_2_gram330_checked

private def box36653_2_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram325_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram331_run0 : Option (Grid 11) := box36653_2_gram331_run0Rows.map Grid.ofRows
private theorem box36653_2_gram331_run0_eq : (box36653_2_gram325_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram331_run0 := by decide +kernel

private theorem box36653_2_gram331_run : box36653_2_gram325_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram331_run0 :=
  box36653_2_gram331_run0_eq

private def box36653_2_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram331_run0 0 0 5 8 (-14746568900761) false).map Grid.toRows)
private def box36653_2_gram331_left : Option (Grid 11) := box36653_2_gram331_leftRows.map Grid.ofRows
private theorem box36653_2_gram331_left_eq : splitChild? row36653Orientation.signs box36653_2_gram331_run0 0 0 5 8 (-14746568900761) false = box36653_2_gram331_left := by decide +kernel

private def box36653_2_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram331_run0 0 0 5 8 (-14746568900761) true).map Grid.toRows)
private def box36653_2_gram331_right : Option (Grid 11) := box36653_2_gram331_rightRows.map Grid.ofRows
private theorem box36653_2_gram331_right_eq : splitChild? row36653Orientation.signs box36653_2_gram331_run0 0 0 5 8 (-14746568900761) true = box36653_2_gram331_right := by decide +kernel

private theorem box36653_2_gram332_run : box36653_2_gram331_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram331_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram331_left

private def box36653_2_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram331_left 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram332_left : Option (Grid 11) := box36653_2_gram332_leftRows.map Grid.ofRows
private theorem box36653_2_gram332_left_eq : splitChild? row36653Orientation.signs box36653_2_gram331_left 0 0 0 8 (118038431887946) false = box36653_2_gram332_left := by decide +kernel

private def box36653_2_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram331_left 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram332_right : Option (Grid 11) := box36653_2_gram332_rightRows.map Grid.ofRows
private theorem box36653_2_gram332_right_eq : splitChild? row36653Orientation.signs box36653_2_gram331_left 0 0 0 8 (118038431887946) true = box36653_2_gram332_right := by decide +kernel

private def box36653_2_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram332_left.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285a185a384604365824380318082508150))).map Grid.toRows)
private def box36653_2_gram333_run0 : Option (Grid 11) := box36653_2_gram333_run0Rows.map Grid.ofRows
private theorem box36653_2_gram333_run0_eq : (box36653_2_gram332_left.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285a185a384604365824380318082508150)) = box36653_2_gram333_run0 := by decide +kernel

private def box36653_2_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram333_run0.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285))).map Grid.toRows)
private def box36653_2_gram333_run8 : Option (Grid 11) := box36653_2_gram333_run8Rows.map Grid.ofRows
private theorem box36653_2_gram333_run8_eq : (box36653_2_gram333_run0.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285)) = box36653_2_gram333_run8 := by decide +kernel

private def box36653_2_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram333_run8.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a84286825360436032326140513260a340612061845463))).map Grid.toRows)
private def box36653_2_gram333_run16 : Option (Grid 11) := box36653_2_gram333_run16Rows.map Grid.ofRows
private theorem box36653_2_gram333_run16_eq : (box36653_2_gram333_run8.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a84286825360436032326140513260a340612061845463)) = box36653_2_gram333_run16 := by decide +kernel

private def box36653_2_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram333_run16.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a8428682536043))).map Grid.toRows)
private def box36653_2_gram333_run24 : Option (Grid 11) := box36653_2_gram333_run24Rows.map Grid.ofRows
private theorem box36653_2_gram333_run24_eq : (box36653_2_gram333_run16.bind (run row36653Orientation.signs 8 0x403232614051543143803240423054206120421053a8428682536043)) = box36653_2_gram333_run24 := by decide +kernel

private def box36653_2_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram333_run24.bind (run row36653Orientation.signs 6 0x403232614051543143803240))).map Grid.toRows)
private def box36653_2_gram333_run32 : Option (Grid 11) := box36653_2_gram333_run32Rows.map Grid.ofRows
private theorem box36653_2_gram333_run32_eq : (box36653_2_gram333_run24.bind (run row36653Orientation.signs 6 0x403232614051543143803240)) = box36653_2_gram333_run32 := by decide +kernel

private theorem box36653_2_gram333_run : box36653_2_gram332_left.bind (run row36653Orientation.signs 38 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285a185a384604365824380318082508150) = box36653_2_gram333_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285a185a384604365824380318082508150 box36653_2_gram333_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285 box36653_2_gram333_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x403232614051543143803240423054206120421053a84286825360436032326140513260a340612061845463 box36653_2_gram333_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x403232614051543143803240423054206120421053a8428682536043 box36653_2_gram333_run24_eq (box36653_2_gram333_run32_eq))))

def box36653_2_gram333 : Tree 11 := .close 38 0x403232614051543143803240423054206120421053a84286825360436032326140513260a3406120618454636453a052605254a15380531053a8a285a185a384604365824380318082508150
private theorem box36653_2_gram333_checked : box36653_2_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram332_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram333_run (by decide +kernel)

private def box36653_2_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram332_right.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a384618464836083408360436582438031808250815081408230))).map Grid.toRows)
private def box36653_2_gram334_run0 : Option (Grid 11) := box36653_2_gram334_run0Rows.map Grid.ofRows
private theorem box36653_2_gram334_run0_eq : (box36653_2_gram332_right.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a384618464836083408360436582438031808250815081408230)) = box36653_2_gram334_run0 := by decide +kernel

private def box36653_2_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram334_run0.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a3846184648360834083))).map Grid.toRows)
private def box36653_2_gram334_run8 : Option (Grid 11) := box36653_2_gram334_run8Rows.map Grid.ofRows
private theorem box36653_2_gram334_run8_eq : (box36653_2_gram334_run0.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a3846184648360834083)) = box36653_2_gram334_run8 := by decide +kernel

private def box36653_2_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram334_run8.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a354645361436043605240516531643154315380438053206120))).map Grid.toRows)
private def box36653_2_gram334_run16 : Option (Grid 11) := box36653_2_gram334_run16Rows.map Grid.ofRows
private theorem box36653_2_gram334_run16_eq : (box36653_2_gram334_run8.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a354645361436043605240516531643154315380438053206120)) = box36653_2_gram334_run16 := by decide +kernel

private def box36653_2_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram334_run16.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a3546453614360436052))).map Grid.toRows)
private def box36653_2_gram334_run24 : Option (Grid 11) := box36653_2_gram334_run24Rows.map Grid.ofRows
private theorem box36653_2_gram334_run24_eq : (box36653_2_gram334_run16.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485438582656584a3546453614360436052)) = box36653_2_gram334_run24 := by decide +kernel

private def box36653_2_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram334_run24.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485))).map Grid.toRows)
private def box36653_2_gram334_run32 : Option (Grid 11) := box36653_2_gram334_run32Rows.map Grid.ofRows
private theorem box36653_2_gram334_run32_eq : (box36653_2_gram334_run24.bind (run row36653Orientation.signs 8 0x65316321316061503240652053a842866485)) = box36653_2_gram334_run32 := by decide +kernel

private def box36653_2_gram334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram334_run32.bind (run row36653Orientation.signs 1 0x6531))).map Grid.toRows)
private def box36653_2_gram334_run40 : Option (Grid 11) := box36653_2_gram334_run40Rows.map Grid.ofRows
private theorem box36653_2_gram334_run40_eq : (box36653_2_gram334_run32.bind (run row36653Orientation.signs 1 0x6531)) = box36653_2_gram334_run40 := by decide +kernel

private theorem box36653_2_gram334_run : box36653_2_gram332_right.bind (run row36653Orientation.signs 41 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a384618464836083408360436582438031808250815081408230) = box36653_2_gram334_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a384618464836083408360436582438031808250815081408230 box36653_2_gram334_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a3846184648360834083 box36653_2_gram334_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x65316321316061503240652053a842866485438582656584a354645361436043605240516531643154315380438053206120 box36653_2_gram334_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x65316321316061503240652053a842866485438582656584a3546453614360436052 box36653_2_gram334_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x65316321316061503240652053a842866485 box36653_2_gram334_run32_eq (box36653_2_gram334_run40_eq)))))

def box36653_2_gram334 : Tree 11 := .close 41 0x65316321316061503240652053a842866485438582656584a3546453614360436052405165316431543153804380532061204210321053a8a384618464836083408360436582438031808250815081408230
private theorem box36653_2_gram334_checked : box36653_2_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram332_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram334_run (by decide +kernel)

def box36653_2_gram332 : Tree 11 := .split 0 0x0 0 8 (118038431887946) box36653_2_gram333 box36653_2_gram334
private theorem box36653_2_gram332_checked : box36653_2_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram332_run box36653_2_gram332_left_eq box36653_2_gram332_right_eq box36653_2_gram333_checked box36653_2_gram334_checked

private def box36653_2_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram331_right.bind (run row36653Orientation.signs 8 0x63213240612042104286826565846184645360435380438053405410658260524051534154a882508150))).map Grid.toRows)
private def box36653_2_gram335_run0 : Option (Grid 11) := box36653_2_gram335_run0Rows.map Grid.ofRows
private theorem box36653_2_gram335_run0_eq : (box36653_2_gram331_right.bind (run row36653Orientation.signs 8 0x63213240612042104286826565846184645360435380438053405410658260524051534154a882508150)) = box36653_2_gram335_run0 := by decide +kernel

private def box36653_2_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram335_run0.bind (run row36653Orientation.signs 8 0x6321324061204210428682656584618464536043538043805340))).map Grid.toRows)
private def box36653_2_gram335_run8 : Option (Grid 11) := box36653_2_gram335_run8Rows.map Grid.ofRows
private theorem box36653_2_gram335_run8_eq : (box36653_2_gram335_run0.bind (run row36653Orientation.signs 8 0x6321324061204210428682656584618464536043538043805340)) = box36653_2_gram335_run8 := by decide +kernel

private def box36653_2_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram335_run8.bind (run row36653Orientation.signs 5 0x63213240612042104286))).map Grid.toRows)
private def box36653_2_gram335_run16 : Option (Grid 11) := box36653_2_gram335_run16Rows.map Grid.ofRows
private theorem box36653_2_gram335_run16_eq : (box36653_2_gram335_run8.bind (run row36653Orientation.signs 5 0x63213240612042104286)) = box36653_2_gram335_run16 := by decide +kernel

private theorem box36653_2_gram335_run : box36653_2_gram331_right.bind (run row36653Orientation.signs 21 0x63213240612042104286826565846184645360435380438053405410658260524051534154a882508150) = box36653_2_gram335_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x63213240612042104286826565846184645360435380438053405410658260524051534154a882508150 box36653_2_gram335_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x6321324061204210428682656584618464536043538043805340 box36653_2_gram335_run8_eq (box36653_2_gram335_run16_eq))

def box36653_2_gram335 : Tree 11 := .close 21 0x63213240612042104286826565846184645360435380438053405410658260524051534154a882508150
private theorem box36653_2_gram335_checked : box36653_2_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram331_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram335_run (by decide +kernel)

def box36653_2_gram331 : Tree 11 := .split 1 0x2150 5 8 (-14746568900761) box36653_2_gram332 box36653_2_gram335
private theorem box36653_2_gram331_checked : box36653_2_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram325_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram331_run box36653_2_gram331_left_eq box36653_2_gram331_right_eq box36653_2_gram332_checked box36653_2_gram335_checked

def box36653_2_gram325 : Tree 11 := .split 4 0x43808140405154a8 0 5 (169684363381540) box36653_2_gram326 box36653_2_gram331
private theorem box36653_2_gram325_checked : box36653_2_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram297_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram325_run box36653_2_gram325_left_eq box36653_2_gram325_right_eq box36653_2_gram326_checked box36653_2_gram331_checked

def box36653_2_gram297 : Tree 11 := .split 1 0x3180 5 8 (-40569534647558) box36653_2_gram298 box36653_2_gram325
private theorem box36653_2_gram297_checked : box36653_2_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram297_run box36653_2_gram297_left_eq box36653_2_gram297_right_eq box36653_2_gram298_checked box36653_2_gram325_checked

private def box36653_2_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram296_right.bind (run row36653Orientation.signs 8 0xa3844083438040515410608340838130))).map Grid.toRows)
private def box36653_2_gram336_run0 : Option (Grid 11) := box36653_2_gram336_run0Rows.map Grid.ofRows
private theorem box36653_2_gram336_run0_eq : (box36653_2_gram296_right.bind (run row36653Orientation.signs 8 0xa3844083438040515410608340838130)) = box36653_2_gram336_run0 := by decide +kernel

private theorem box36653_2_gram336_run : box36653_2_gram296_right.bind (run row36653Orientation.signs 8 0xa3844083438040515410608340838130) = box36653_2_gram336_run0 :=
  box36653_2_gram336_run0_eq

private def box36653_2_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram336_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram336_left : Option (Grid 11) := box36653_2_gram336_leftRows.map Grid.ofRows
private theorem box36653_2_gram336_left_eq : splitChild? row36653Orientation.signs box36653_2_gram336_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram336_left := by decide +kernel

private def box36653_2_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram336_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram336_right : Option (Grid 11) := box36653_2_gram336_rightRows.map Grid.ofRows
private theorem box36653_2_gram336_right_eq : splitChild? row36653Orientation.signs box36653_2_gram336_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram336_right := by decide +kernel

private def box36653_2_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram336_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram337_run0 : Option (Grid 11) := box36653_2_gram337_run0Rows.map Grid.ofRows
private theorem box36653_2_gram337_run0_eq : (box36653_2_gram336_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram337_run0 := by decide +kernel

private theorem box36653_2_gram337_run : box36653_2_gram336_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_2_gram337_run0 :=
  box36653_2_gram337_run0_eq

private def box36653_2_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram337_run0 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram337_left : Option (Grid 11) := box36653_2_gram337_leftRows.map Grid.ofRows
private theorem box36653_2_gram337_left_eq : splitChild? row36653Orientation.signs box36653_2_gram337_run0 0 0 0 5 (169684363381540) false = box36653_2_gram337_left := by decide +kernel

private def box36653_2_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram337_run0 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram337_right : Option (Grid 11) := box36653_2_gram337_rightRows.map Grid.ofRows
private theorem box36653_2_gram337_right_eq : splitChild? row36653Orientation.signs box36653_2_gram337_run0 0 0 0 5 (169684363381540) true = box36653_2_gram337_right := by decide +kernel

private def box36653_2_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram337_left.bind (run row36653Orientation.signs 8 0x54315360436031605486658440636143605231606430652061205410658461844063645360526520654360524380541053a8a354654340512150534053205410))).map Grid.toRows)
private def box36653_2_gram338_run0 : Option (Grid 11) := box36653_2_gram338_run0Rows.map Grid.ofRows
private theorem box36653_2_gram338_run0_eq : (box36653_2_gram337_left.bind (run row36653Orientation.signs 8 0x54315360436031605486658440636143605231606430652061205410658461844063645360526520654360524380541053a8a354654340512150534053205410)) = box36653_2_gram338_run0 := by decide +kernel

private def box36653_2_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram338_run0.bind (run row36653Orientation.signs 8 0x543153604360316054866584406361436052316064306520612054106584618440636453605265206543605243805410))).map Grid.toRows)
private def box36653_2_gram338_run8 : Option (Grid 11) := box36653_2_gram338_run8Rows.map Grid.ofRows
private theorem box36653_2_gram338_run8_eq : (box36653_2_gram338_run0.bind (run row36653Orientation.signs 8 0x543153604360316054866584406361436052316064306520612054106584618440636453605265206543605243805410)) = box36653_2_gram338_run8 := by decide +kernel

private def box36653_2_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram338_run8.bind (run row36653Orientation.signs 8 0x5431536043603160548665844063614360523160643065206120541065846184))).map Grid.toRows)
private def box36653_2_gram338_run16 : Option (Grid 11) := box36653_2_gram338_run16Rows.map Grid.ofRows
private theorem box36653_2_gram338_run16_eq : (box36653_2_gram338_run8.bind (run row36653Orientation.signs 8 0x5431536043603160548665844063614360523160643065206120541065846184)) = box36653_2_gram338_run16 := by decide +kernel

private def box36653_2_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram338_run16.bind (run row36653Orientation.signs 8 0x54315360436031605486658440636143))).map Grid.toRows)
private def box36653_2_gram338_run24 : Option (Grid 11) := box36653_2_gram338_run24Rows.map Grid.ofRows
private theorem box36653_2_gram338_run24_eq : (box36653_2_gram338_run16.bind (run row36653Orientation.signs 8 0x54315360436031605486658440636143)) = box36653_2_gram338_run24 := by decide +kernel

private theorem box36653_2_gram338_run : box36653_2_gram337_left.bind (run row36653Orientation.signs 32 0x54315360436031605486658440636143605231606430652061205410658461844063645360526520654360524380541053a8a354654340512150534053205410) = box36653_2_gram338_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x54315360436031605486658440636143605231606430652061205410658461844063645360526520654360524380541053a8a354654340512150534053205410 box36653_2_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x543153604360316054866584406361436052316064306520612054106584618440636453605265206543605243805410 box36653_2_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x5431536043603160548665844063614360523160643065206120541065846184 box36653_2_gram338_run16_eq (box36653_2_gram338_run24_eq)))

def box36653_2_gram338 : Tree 11 := .close 32 0x54315360436031605486658440636143605231606430652061205410658461844063645360526520654360524380541053a8a354654340512150534053205410
private theorem box36653_2_gram338_checked : box36653_2_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram337_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram338_run (by decide +kernel)

private def box36653_2_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram337_right.bind (run row36653Orientation.signs 8 0x50415460643065204063605240516520658464536543605243805340541053a8a354405165805340652053205410))).map Grid.toRows)
private def box36653_2_gram339_run0 : Option (Grid 11) := box36653_2_gram339_run0Rows.map Grid.ofRows
private theorem box36653_2_gram339_run0_eq : (box36653_2_gram337_right.bind (run row36653Orientation.signs 8 0x50415460643065204063605240516520658464536543605243805340541053a8a354405165805340652053205410)) = box36653_2_gram339_run0 := by decide +kernel

private def box36653_2_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram339_run0.bind (run row36653Orientation.signs 8 0x504154606430652040636052405165206584645365436052438053405410))).map Grid.toRows)
private def box36653_2_gram339_run8 : Option (Grid 11) := box36653_2_gram339_run8Rows.map Grid.ofRows
private theorem box36653_2_gram339_run8_eq : (box36653_2_gram339_run0.bind (run row36653Orientation.signs 8 0x504154606430652040636052405165206584645365436052438053405410)) = box36653_2_gram339_run8 := by decide +kernel

private def box36653_2_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram339_run8.bind (run row36653Orientation.signs 7 0x5041546064306520406360524051))).map Grid.toRows)
private def box36653_2_gram339_run16 : Option (Grid 11) := box36653_2_gram339_run16Rows.map Grid.ofRows
private theorem box36653_2_gram339_run16_eq : (box36653_2_gram339_run8.bind (run row36653Orientation.signs 7 0x5041546064306520406360524051)) = box36653_2_gram339_run16 := by decide +kernel

private theorem box36653_2_gram339_run : box36653_2_gram337_right.bind (run row36653Orientation.signs 23 0x50415460643065204063605240516520658464536543605243805340541053a8a354405165805340652053205410) = box36653_2_gram339_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x50415460643065204063605240516520658464536543605243805340541053a8a354405165805340652053205410 box36653_2_gram339_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x504154606430652040636052405165206584645365436052438053405410 box36653_2_gram339_run8_eq (box36653_2_gram339_run16_eq))

def box36653_2_gram339 : Tree 11 := .close 23 0x50415460643065204063605240516520658464536543605243805340541053a8a354405165805340652053205410
private theorem box36653_2_gram339_checked : box36653_2_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram337_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram339_run (by decide +kernel)

def box36653_2_gram337 : Tree 11 := .split 1 0x53a8 0 5 (169684363381540) box36653_2_gram338 box36653_2_gram339
private theorem box36653_2_gram337_checked : box36653_2_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram336_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram337_run box36653_2_gram337_left_eq box36653_2_gram337_right_eq box36653_2_gram338_checked box36653_2_gram339_checked

private def box36653_2_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram336_right.bind (run row36653Orientation.signs 8 0x506265846043438064305410405154a8))).map Grid.toRows)
private def box36653_2_gram340_run0 : Option (Grid 11) := box36653_2_gram340_run0Rows.map Grid.ofRows
private theorem box36653_2_gram340_run0_eq : (box36653_2_gram336_right.bind (run row36653Orientation.signs 8 0x506265846043438064305410405154a8)) = box36653_2_gram340_run0 := by decide +kernel

private theorem box36653_2_gram340_run : box36653_2_gram336_right.bind (run row36653Orientation.signs 8 0x506265846043438064305410405154a8) = box36653_2_gram340_run0 :=
  box36653_2_gram340_run0_eq

def box36653_2_gram340 : Tree 11 := .close 8 0x506265846043438064305410405154a8
private theorem box36653_2_gram340_checked : box36653_2_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram336_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram340_run (by decide +kernel)

def box36653_2_gram336 : Tree 11 := .split 8 0xa3844083438040515410608340838130 5 8 (-40569534647558) box36653_2_gram337 box36653_2_gram340
private theorem box36653_2_gram336_checked : box36653_2_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram336_run box36653_2_gram336_left_eq box36653_2_gram336_right_eq box36653_2_gram337_checked box36653_2_gram340_checked

def box36653_2_gram296 : Tree 11 := .split 1 0x4051 0 8 (143861397634743) box36653_2_gram297 box36653_2_gram336
theorem box36653_2_gram296_checked : box36653_2_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram268_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram296_run box36653_2_gram296_left_eq box36653_2_gram296_right_eq box36653_2_gram297_checked box36653_2_gram336_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
