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
private def box36653_11_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram419_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram420_run0 : Option (Grid 11) := box36653_11_gram420_run0Rows.map Grid.ofRows
private theorem box36653_11_gram420_run0_eq : (box36653_11_gram419_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram420_run0 := by decide +kernel

private theorem box36653_11_gram420_run : box36653_11_gram419_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram420_run0 :=
  box36653_11_gram420_run0_eq

private def box36653_11_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram420_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram420_left : Option (Grid 11) := box36653_11_gram420_leftRows.map Grid.ofRows
private theorem box36653_11_gram420_left_eq : splitChild? row36653Orientation.signs box36653_11_gram420_run0 0 0 0 8 (149470853236539) false = box36653_11_gram420_left := by decide +kernel

private def box36653_11_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram420_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram420_right : Option (Grid 11) := box36653_11_gram420_rightRows.map Grid.ofRows
private theorem box36653_11_gram420_right_eq : splitChild? row36653Orientation.signs box36653_11_gram420_run0 0 0 0 8 (149470853236539) true = box36653_11_gram420_right := by decide +kernel

private theorem box36653_11_gram421_run : box36653_11_gram420_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram420_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram420_left

private def box36653_11_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram420_left 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram421_left : Option (Grid 11) := box36653_11_gram421_leftRows.map Grid.ofRows
private theorem box36653_11_gram421_left_eq : splitChild? row36653Orientation.signs box36653_11_gram420_left 0 0 5 8 (-149470853236540) false = box36653_11_gram421_left := by decide +kernel

private def box36653_11_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram420_left 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram421_right : Option (Grid 11) := box36653_11_gram421_rightRows.map Grid.ofRows
private theorem box36653_11_gram421_right_eq : splitChild? row36653Orientation.signs box36653_11_gram420_left 0 0 5 8 (-149470853236540) true = box36653_11_gram421_right := by decide +kernel

private def box36653_11_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram421_left.bind (run row36653Orientation.signs 7 0xa052a285a154821054a882a581a5))).map Grid.toRows)
private def box36653_11_gram422_run0 : Option (Grid 11) := box36653_11_gram422_run0Rows.map Grid.ofRows
private theorem box36653_11_gram422_run0_eq : (box36653_11_gram421_left.bind (run row36653Orientation.signs 7 0xa052a285a154821054a882a581a5)) = box36653_11_gram422_run0 := by decide +kernel

private theorem box36653_11_gram422_run : box36653_11_gram421_left.bind (run row36653Orientation.signs 7 0xa052a285a154821054a882a581a5) = box36653_11_gram422_run0 :=
  box36653_11_gram422_run0_eq

private def box36653_11_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram422_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram422_left : Option (Grid 11) := box36653_11_gram422_leftRows.map Grid.ofRows
private theorem box36653_11_gram422_left_eq : splitChild? row36653Orientation.signs box36653_11_gram422_run0 0 0 0 5 (124518222493661) false = box36653_11_gram422_left := by decide +kernel

private def box36653_11_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram422_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram422_right : Option (Grid 11) := box36653_11_gram422_rightRows.map Grid.ofRows
private theorem box36653_11_gram422_right_eq : splitChild? row36653Orientation.signs box36653_11_gram422_run0 0 0 0 5 (124518222493661) true = box36653_11_gram422_right := by decide +kernel

private def box36653_11_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram422_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_11_gram423_run0 : Option (Grid 11) := box36653_11_gram423_run0Rows.map Grid.ofRows
private theorem box36653_11_gram423_run0_eq : (box36653_11_gram422_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_11_gram423_run0 := by decide +kernel

private theorem box36653_11_gram423_run : box36653_11_gram422_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_11_gram423_run0 :=
  box36653_11_gram423_run0_eq

private def box36653_11_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram423_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram423_left : Option (Grid 11) := box36653_11_gram423_leftRows.map Grid.ofRows
private theorem box36653_11_gram423_left_eq : splitChild? row36653Orientation.signs box36653_11_gram423_run0 0 0 0 8 (124518222493661) false = box36653_11_gram423_left := by decide +kernel

private def box36653_11_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram423_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram423_right : Option (Grid 11) := box36653_11_gram423_rightRows.map Grid.ofRows
private theorem box36653_11_gram423_right_eq : splitChild? row36653Orientation.signs box36653_11_gram423_run0 0 0 0 8 (124518222493661) true = box36653_11_gram423_right := by decide +kernel

private def box36653_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram423_left.bind (run row36653Orientation.signs 8 0xa285a054a05282103210a285a083318081508210))).map Grid.toRows)
private def box36653_11_gram424_run0 : Option (Grid 11) := box36653_11_gram424_run0Rows.map Grid.ofRows
private theorem box36653_11_gram424_run0_eq : (box36653_11_gram423_left.bind (run row36653Orientation.signs 8 0xa285a054a05282103210a285a083318081508210)) = box36653_11_gram424_run0 := by decide +kernel

private def box36653_11_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram424_run0.bind (run row36653Orientation.signs 2 0xa285a054))).map Grid.toRows)
private def box36653_11_gram424_run8 : Option (Grid 11) := box36653_11_gram424_run8Rows.map Grid.ofRows
private theorem box36653_11_gram424_run8_eq : (box36653_11_gram424_run0.bind (run row36653Orientation.signs 2 0xa285a054)) = box36653_11_gram424_run8 := by decide +kernel

private theorem box36653_11_gram424_run : box36653_11_gram423_left.bind (run row36653Orientation.signs 10 0xa285a054a05282103210a285a083318081508210) = box36653_11_gram424_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa285a054a05282103210a285a083318081508210 box36653_11_gram424_run0_eq (box36653_11_gram424_run8_eq)

private def box36653_11_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram424_run8 0 0 5 8 (-174423483979418) false).map Grid.toRows)
private def box36653_11_gram424_left : Option (Grid 11) := box36653_11_gram424_leftRows.map Grid.ofRows
private theorem box36653_11_gram424_left_eq : splitChild? row36653Orientation.signs box36653_11_gram424_run8 0 0 5 8 (-174423483979418) false = box36653_11_gram424_left := by decide +kernel

private def box36653_11_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram424_run8 0 0 5 8 (-174423483979418) true).map Grid.toRows)
private def box36653_11_gram424_right : Option (Grid 11) := box36653_11_gram424_rightRows.map Grid.ofRows
private theorem box36653_11_gram424_right_eq : splitChild? row36653Orientation.signs box36653_11_gram424_run8 0 0 5 8 (-174423483979418) true = box36653_11_gram424_right := by decide +kernel

private def box36653_11_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram424_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a84085a0836052a3216580a18031808150))).map Grid.toRows)
private def box36653_11_gram425_run0 : Option (Grid 11) := box36653_11_gram425_run0Rows.map Grid.ofRows
private theorem box36653_11_gram425_run0_eq : (box36653_11_gram424_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a84085a0836052a3216580a18031808150)) = box36653_11_gram425_run0 := by decide +kernel

private def box36653_11_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram425_run0.bind (run row36653Orientation.signs 5 0xa054a08354a0a36054a8))).map Grid.toRows)
private def box36653_11_gram425_run8 : Option (Grid 11) := box36653_11_gram425_run8Rows.map Grid.ofRows
private theorem box36653_11_gram425_run8_eq : (box36653_11_gram425_run0.bind (run row36653Orientation.signs 5 0xa054a08354a0a36054a8)) = box36653_11_gram425_run8 := by decide +kernel

private theorem box36653_11_gram425_run : box36653_11_gram424_left.bind (run row36653Orientation.signs 13 0xa054a08354a0a36054a84085a0836052a3216580a18031808150) = box36653_11_gram425_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa054a08354a0a36054a84085a0836052a3216580a18031808150 box36653_11_gram425_run0_eq (box36653_11_gram425_run8_eq)

def box36653_11_gram425 : Tree 11 := .close 13 0xa054a08354a0a36054a84085a0836052a3216580a18031808150
private theorem box36653_11_gram425_checked : box36653_11_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram424_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram425_run (by decide +kernel)

private def box36653_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram424_right.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a0836052a32165a8a285))).map Grid.toRows)
private def box36653_11_gram426_run0 : Option (Grid 11) := box36653_11_gram426_run0Rows.map Grid.ofRows
private theorem box36653_11_gram426_run0_eq : (box36653_11_gram424_right.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a0836052a32165a8a285)) = box36653_11_gram426_run0 := by decide +kernel

private def box36653_11_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram426_run0.bind (run row36653Orientation.signs 2 0xa083a051))).map Grid.toRows)
private def box36653_11_gram426_run8 : Option (Grid 11) := box36653_11_gram426_run8Rows.map Grid.ofRows
private theorem box36653_11_gram426_run8_eq : (box36653_11_gram426_run0.bind (run row36653Orientation.signs 2 0xa083a051)) = box36653_11_gram426_run8 := by decide +kernel

private theorem box36653_11_gram426_run : box36653_11_gram424_right.bind (run row36653Orientation.signs 10 0xa083a051a360a150a120a0836052a32165a8a285) = box36653_11_gram426_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a051a360a150a120a0836052a32165a8a285 box36653_11_gram426_run0_eq (box36653_11_gram426_run8_eq)

def box36653_11_gram426 : Tree 11 := .close 10 0xa083a051a360a150a120a0836052a32165a8a285
private theorem box36653_11_gram426_checked : box36653_11_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram424_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram426_run (by decide +kernel)

def box36653_11_gram424 : Tree 11 := .split 10 0xa285a054a05282103210a285a083318081508210 5 8 (-174423483979418) box36653_11_gram425 box36653_11_gram426
private theorem box36653_11_gram424_checked : box36653_11_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram423_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram424_run box36653_11_gram424_left_eq box36653_11_gram424_right_eq box36653_11_gram425_checked box36653_11_gram426_checked

private def box36653_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram423_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210))).map Grid.toRows)
private def box36653_11_gram427_run0 : Option (Grid 11) := box36653_11_gram427_run0Rows.map Grid.ofRows
private theorem box36653_11_gram427_run0_eq : (box36653_11_gram423_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210)) = box36653_11_gram427_run0 := by decide +kernel

private def box36653_11_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram427_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a3424380))).map Grid.toRows)
private def box36653_11_gram427_run8 : Option (Grid 11) := box36653_11_gram427_run8Rows.map Grid.ofRows
private theorem box36653_11_gram427_run8_eq : (box36653_11_gram427_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a384a054a083a052a3424380)) = box36653_11_gram427_run8 := by decide +kernel

private def box36653_11_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram427_run8.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_11_gram427_run16 : Option (Grid 11) := box36653_11_gram427_run16Rows.map Grid.ofRows
private theorem box36653_11_gram427_run16_eq : (box36653_11_gram427_run8.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_11_gram427_run16 := by decide +kernel

private theorem box36653_11_gram427_run : box36653_11_gram423_right.bind (run row36653Orientation.signs 19 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210) = box36653_11_gram427_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210 box36653_11_gram427_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a360a384a054a083a052a3424380 box36653_11_gram427_run8_eq (box36653_11_gram427_run16_eq))

def box36653_11_gram427 : Tree 11 := .close 19 0xa450541040a5a083a360a384a054a083a052a342438042104286a685a2854085605265808210
private theorem box36653_11_gram427_checked : box36653_11_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram423_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram427_run (by decide +kernel)

def box36653_11_gram423 : Tree 11 := .split 2 0x81502150 0 8 (124518222493661) box36653_11_gram424 box36653_11_gram427
private theorem box36653_11_gram423_checked : box36653_11_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram422_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram423_run box36653_11_gram423_left_eq box36653_11_gram423_right_eq box36653_11_gram424_checked box36653_11_gram427_checked

private def box36653_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram422_right.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a054438064506520541082104210408560524051658081502150))).map Grid.toRows)
private def box36653_11_gram428_run0 : Option (Grid 11) := box36653_11_gram428_run0Rows.map Grid.ofRows
private theorem box36653_11_gram428_run0_eq : (box36653_11_gram422_right.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a054438064506520541082104210408560524051658081502150)) = box36653_11_gram428_run0 := by decide +kernel

private def box36653_11_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram428_run0.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a0544380645065205410))).map Grid.toRows)
private def box36653_11_gram428_run8 : Option (Grid 11) := box36653_11_gram428_run8Rows.map Grid.ofRows
private theorem box36653_11_gram428_run8_eq : (box36653_11_gram428_run0.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a0544380645065205410)) = box36653_11_gram428_run8 := by decide +kernel

private def box36653_11_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram428_run8.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286))).map Grid.toRows)
private def box36653_11_gram428_run16 : Option (Grid 11) := box36653_11_gram428_run16Rows.map Grid.ofRows
private theorem box36653_11_gram428_run16_eq : (box36653_11_gram428_run8.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286)) = box36653_11_gram428_run16 := by decide +kernel

private def box36653_11_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram428_run16.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450))).map Grid.toRows)
private def box36653_11_gram428_run24 : Option (Grid 11) := box36653_11_gram428_run24Rows.map Grid.ofRows
private theorem box36653_11_gram428_run24_eq : (box36653_11_gram428_run16.bind (run row36653Orientation.signs 8 0xa410408664a580a550a4a154a054605265a054a0a450)) = box36653_11_gram428_run24 := by decide +kernel

private def box36653_11_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram428_run24.bind (run row36653Orientation.signs 3 0xa410408664a5))).map Grid.toRows)
private def box36653_11_gram428_run32 : Option (Grid 11) := box36653_11_gram428_run32Rows.map Grid.ofRows
private theorem box36653_11_gram428_run32_eq : (box36653_11_gram428_run24.bind (run row36653Orientation.signs 3 0xa410408664a5)) = box36653_11_gram428_run32 := by decide +kernel

private theorem box36653_11_gram428_run : box36653_11_gram422_right.bind (run row36653Orientation.signs 35 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a054438064506520541082104210408560524051658081502150) = box36653_11_gram428_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a054438064506520541082104210408560524051658081502150 box36653_11_gram428_run0_eq (run_from_eq row36653Orientation.signs 8 19 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a0544380645065205410 box36653_11_gram428_run8_eq (run_from_eq row36653Orientation.signs 8 11 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286 box36653_11_gram428_run16_eq (run_from_eq row36653Orientation.signs 8 3 0xa410408664a580a550a4a154a054605265a054a0a450 box36653_11_gram428_run24_eq (box36653_11_gram428_run32_eq))))

def box36653_11_gram428 : Tree 11 := .close 35 0xa410408664a580a550a4a154a054605265a054a0a450a640541040a5a083a360a083a3424286a685a2858254a054438064506520541082104210408560524051658081502150
private theorem box36653_11_gram428_checked : box36653_11_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram422_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram428_run (by decide +kernel)

def box36653_11_gram422 : Tree 11 := .split 7 0xa052a285a154821054a882a581a5 0 5 (124518222493661) box36653_11_gram423 box36653_11_gram428
private theorem box36653_11_gram422_checked : box36653_11_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram421_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram422_run box36653_11_gram422_left_eq box36653_11_gram422_right_eq box36653_11_gram423_checked box36653_11_gram428_checked

private theorem box36653_11_gram429_run : box36653_11_gram421_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram421_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram421_right

private def box36653_11_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram421_right 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram429_left : Option (Grid 11) := box36653_11_gram429_leftRows.map Grid.ofRows
private theorem box36653_11_gram429_left_eq : splitChild? row36653Orientation.signs box36653_11_gram421_right 0 0 5 8 (-124518222493662) false = box36653_11_gram429_left := by decide +kernel

private def box36653_11_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram421_right 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram429_right : Option (Grid 11) := box36653_11_gram429_rightRows.map Grid.ofRows
private theorem box36653_11_gram429_right_eq : splitChild? row36653Orientation.signs box36653_11_gram421_right 0 0 5 8 (-124518222493662) true = box36653_11_gram429_right := by decide +kernel

private theorem box36653_11_gram430_run : box36653_11_gram429_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram429_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram429_left

private def box36653_11_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram429_left 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram430_left : Option (Grid 11) := box36653_11_gram430_leftRows.map Grid.ofRows
private theorem box36653_11_gram430_left_eq : splitChild? row36653Orientation.signs box36653_11_gram429_left 0 0 0 5 (124518222493661) false = box36653_11_gram430_left := by decide +kernel

private def box36653_11_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram429_left 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram430_right : Option (Grid 11) := box36653_11_gram430_rightRows.map Grid.ofRows
private theorem box36653_11_gram430_right_eq : splitChild? row36653Orientation.signs box36653_11_gram429_left 0 0 0 5 (124518222493661) true = box36653_11_gram430_right := by decide +kernel

private def box36653_11_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram430_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram431_run0 : Option (Grid 11) := box36653_11_gram431_run0Rows.map Grid.ofRows
private theorem box36653_11_gram431_run0_eq : (box36653_11_gram430_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram431_run0 := by decide +kernel

private theorem box36653_11_gram431_run : box36653_11_gram430_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram431_run0 :=
  box36653_11_gram431_run0_eq

private def box36653_11_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram431_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram431_left : Option (Grid 11) := box36653_11_gram431_leftRows.map Grid.ofRows
private theorem box36653_11_gram431_left_eq : splitChild? row36653Orientation.signs box36653_11_gram431_run0 0 0 0 8 (124518222493661) false = box36653_11_gram431_left := by decide +kernel

private def box36653_11_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram431_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram431_right : Option (Grid 11) := box36653_11_gram431_rightRows.map Grid.ofRows
private theorem box36653_11_gram431_right_eq : splitChild? row36653Orientation.signs box36653_11_gram431_run0 0 0 0 8 (124518222493661) true = box36653_11_gram431_right := by decide +kernel

private def box36653_11_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram431_left.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_11_gram432_run0 : Option (Grid 11) := box36653_11_gram432_run0Rows.map Grid.ofRows
private theorem box36653_11_gram432_run0_eq : (box36653_11_gram431_left.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_11_gram432_run0 := by decide +kernel

private theorem box36653_11_gram432_run : box36653_11_gram431_left.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_11_gram432_run0 :=
  box36653_11_gram432_run0_eq

private def box36653_11_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram432_run0 0 0 0 5 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram432_left : Option (Grid 11) := box36653_11_gram432_leftRows.map Grid.ofRows
private theorem box36653_11_gram432_left_eq : splitChild? row36653Orientation.signs box36653_11_gram432_run0 0 0 0 5 (112041907122222) false = box36653_11_gram432_left := by decide +kernel

private def box36653_11_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram432_run0 0 0 0 5 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram432_right : Option (Grid 11) := box36653_11_gram432_rightRows.map Grid.ofRows
private theorem box36653_11_gram432_right_eq : splitChild? row36653Orientation.signs box36653_11_gram432_run0 0 0 0 5 (112041907122222) true = box36653_11_gram432_right := by decide +kernel

private def box36653_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram432_left.bind (run row36653Orientation.signs 6 0xa083a321a120a08531802150))).map Grid.toRows)
private def box36653_11_gram433_run0 : Option (Grid 11) := box36653_11_gram433_run0Rows.map Grid.ofRows
private theorem box36653_11_gram433_run0_eq : (box36653_11_gram432_left.bind (run row36653Orientation.signs 6 0xa083a321a120a08531802150)) = box36653_11_gram433_run0 := by decide +kernel

private theorem box36653_11_gram433_run : box36653_11_gram432_left.bind (run row36653Orientation.signs 6 0xa083a321a120a08531802150) = box36653_11_gram433_run0 :=
  box36653_11_gram433_run0_eq

def box36653_11_gram433 : Tree 11 := .close 6 0xa083a321a120a08531802150
private theorem box36653_11_gram433_checked : box36653_11_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram432_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram433_run (by decide +kernel)

private def box36653_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram432_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a32131505320a12053a8a285a083a321a12082103210a285a083a3213180825081502150))).map Grid.toRows)
private def box36653_11_gram434_run0 : Option (Grid 11) := box36653_11_gram434_run0Rows.map Grid.ofRows
private theorem box36653_11_gram434_run0_eq : (box36653_11_gram432_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a32131505320a12053a8a285a083a321a12082103210a285a083a3213180825081502150)) = box36653_11_gram434_run0 := by decide +kernel

private def box36653_11_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram434_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a32131505320a12053a8a285a083a321a1208210))).map Grid.toRows)
private def box36653_11_gram434_run8 : Option (Grid 11) := box36653_11_gram434_run8Rows.map Grid.ofRows
private theorem box36653_11_gram434_run8_eq : (box36653_11_gram434_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a051a32131505320a12053a8a285a083a321a1208210)) = box36653_11_gram434_run8 := by decide +kernel

private def box36653_11_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram434_run8.bind (run row36653Orientation.signs 6 0x80a5a085a083a051a3213150))).map Grid.toRows)
private def box36653_11_gram434_run16 : Option (Grid 11) := box36653_11_gram434_run16Rows.map Grid.ofRows
private theorem box36653_11_gram434_run16_eq : (box36653_11_gram434_run8.bind (run row36653Orientation.signs 6 0x80a5a085a083a051a3213150)) = box36653_11_gram434_run16 := by decide +kernel

private theorem box36653_11_gram434_run : box36653_11_gram432_right.bind (run row36653Orientation.signs 22 0x80a5a085a083a051a32131505320a12053a8a285a083a321a12082103210a285a083a3213180825081502150) = box36653_11_gram434_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x80a5a085a083a051a32131505320a12053a8a285a083a321a12082103210a285a083a3213180825081502150 box36653_11_gram434_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x80a5a085a083a051a32131505320a12053a8a285a083a321a1208210 box36653_11_gram434_run8_eq (box36653_11_gram434_run16_eq))

def box36653_11_gram434 : Tree 11 := .close 22 0x80a5a085a083a051a32131505320a12053a8a285a083a321a12082103210a285a083a3213180825081502150
private theorem box36653_11_gram434_checked : box36653_11_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram432_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram434_run (by decide +kernel)

def box36653_11_gram432 : Tree 11 := .split 4 0xa052a28582108150 0 5 (112041907122222) box36653_11_gram433 box36653_11_gram434
private theorem box36653_11_gram432_checked : box36653_11_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram431_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram432_run box36653_11_gram432_left_eq box36653_11_gram432_right_eq box36653_11_gram433_checked box36653_11_gram434_checked

private def box36653_11_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram431_right.bind (run row36653Orientation.signs 8 0xa0526052a28565825310821031808150))).map Grid.toRows)
private def box36653_11_gram435_run0 : Option (Grid 11) := box36653_11_gram435_run0Rows.map Grid.ofRows
private theorem box36653_11_gram435_run0_eq : (box36653_11_gram431_right.bind (run row36653Orientation.signs 8 0xa0526052a28565825310821031808150)) = box36653_11_gram435_run0 := by decide +kernel

private theorem box36653_11_gram435_run : box36653_11_gram431_right.bind (run row36653Orientation.signs 8 0xa0526052a28565825310821031808150) = box36653_11_gram435_run0 :=
  box36653_11_gram435_run0_eq

private def box36653_11_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram435_run0 0 0 0 5 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram435_left : Option (Grid 11) := box36653_11_gram435_leftRows.map Grid.ofRows
private theorem box36653_11_gram435_left_eq : splitChild? row36653Orientation.signs box36653_11_gram435_run0 0 0 0 5 (112041907122222) false = box36653_11_gram435_left := by decide +kernel

private def box36653_11_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram435_run0 0 0 0 5 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram435_right : Option (Grid 11) := box36653_11_gram435_rightRows.map Grid.ofRows
private theorem box36653_11_gram435_right_eq : splitChild? row36653Orientation.signs box36653_11_gram435_run0 0 0 0 5 (112041907122222) true = box36653_11_gram435_right := by decide +kernel

private def box36653_11_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram435_left.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342438042104286a28540855380536082502150))).map Grid.toRows)
private def box36653_11_gram436_run0 : Option (Grid 11) := box36653_11_gram436_run0Rows.map Grid.ofRows
private theorem box36653_11_gram436_run0_eq : (box36653_11_gram435_left.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342438042104286a28540855380536082502150)) = box36653_11_gram436_run0 := by decide +kernel

private def box36653_11_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram436_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a3424380))).map Grid.toRows)
private def box36653_11_gram436_run8 : Option (Grid 11) := box36653_11_gram436_run8Rows.map Grid.ofRows
private theorem box36653_11_gram436_run8_eq : (box36653_11_gram436_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a3424380)) = box36653_11_gram436_run8 := by decide +kernel

private def box36653_11_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram436_run8.bind (run row36653Orientation.signs 3 0xa085a054a083))).map Grid.toRows)
private def box36653_11_gram436_run16 : Option (Grid 11) := box36653_11_gram436_run16Rows.map Grid.ofRows
private theorem box36653_11_gram436_run16_eq : (box36653_11_gram436_run8.bind (run row36653Orientation.signs 3 0xa085a054a083)) = box36653_11_gram436_run16 := by decide +kernel

private theorem box36653_11_gram436_run : box36653_11_gram435_left.bind (run row36653Orientation.signs 19 0xa085a054a083a35154313150a12053a8a083a342438042104286a28540855380536082502150) = box36653_11_gram436_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a054a083a35154313150a12053a8a083a342438042104286a28540855380536082502150 box36653_11_gram436_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a054a083a35154313150a12053a8a083a3424380 box36653_11_gram436_run8_eq (box36653_11_gram436_run16_eq))

def box36653_11_gram436 : Tree 11 := .close 19 0xa085a054a083a35154313150a12053a8a083a342438042104286a28540855380536082502150
private theorem box36653_11_gram436_checked : box36653_11_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram435_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram436_run (by decide +kernel)

private def box36653_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram435_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a685a0836052a321318081502150))).map Grid.toRows)
private def box36653_11_gram437_run0 : Option (Grid 11) := box36653_11_gram437_run0Rows.map Grid.ofRows
private theorem box36653_11_gram437_run0_eq : (box36653_11_gram435_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a685a0836052a321318081502150)) = box36653_11_gram437_run0 := by decide +kernel

private def box36653_11_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram437_run0.bind (run row36653Orientation.signs 4 0x3250532053a832a8))).map Grid.toRows)
private def box36653_11_gram437_run8 : Option (Grid 11) := box36653_11_gram437_run8Rows.map Grid.ofRows
private theorem box36653_11_gram437_run8_eq : (box36653_11_gram437_run0.bind (run row36653Orientation.signs 4 0x3250532053a832a8)) = box36653_11_gram437_run8 := by decide +kernel

private theorem box36653_11_gram437_run : box36653_11_gram435_right.bind (run row36653Orientation.signs 12 0x3250532053a832a8a360a685a0836052a321318081502150) = box36653_11_gram437_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x3250532053a832a8a360a685a0836052a321318081502150 box36653_11_gram437_run0_eq (box36653_11_gram437_run8_eq)

def box36653_11_gram437 : Tree 11 := .close 12 0x3250532053a832a8a360a685a0836052a321318081502150
private theorem box36653_11_gram437_checked : box36653_11_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram435_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram437_run (by decide +kernel)

def box36653_11_gram435 : Tree 11 := .split 8 0xa0526052a28565825310821031808150 0 5 (112041907122222) box36653_11_gram436 box36653_11_gram437
private theorem box36653_11_gram435_checked : box36653_11_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram431_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram435_run box36653_11_gram435_left_eq box36653_11_gram435_right_eq box36653_11_gram436_checked box36653_11_gram437_checked

def box36653_11_gram431 : Tree 11 := .split 1 0x2150 0 8 (124518222493661) box36653_11_gram432 box36653_11_gram435
private theorem box36653_11_gram431_checked : box36653_11_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram430_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram431_run box36653_11_gram431_left_eq box36653_11_gram431_right_eq box36653_11_gram432_checked box36653_11_gram435_checked

private def box36653_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram430_right.bind (run row36653Orientation.signs 6 0xa052a2858210408540512150))).map Grid.toRows)
private def box36653_11_gram438_run0 : Option (Grid 11) := box36653_11_gram438_run0Rows.map Grid.ofRows
private theorem box36653_11_gram438_run0_eq : (box36653_11_gram430_right.bind (run row36653Orientation.signs 6 0xa052a2858210408540512150)) = box36653_11_gram438_run0 := by decide +kernel

private theorem box36653_11_gram438_run : box36653_11_gram430_right.bind (run row36653Orientation.signs 6 0xa052a2858210408540512150) = box36653_11_gram438_run0 :=
  box36653_11_gram438_run0_eq

private def box36653_11_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram438_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram438_left : Option (Grid 11) := box36653_11_gram438_leftRows.map Grid.ofRows
private theorem box36653_11_gram438_left_eq : splitChild? row36653Orientation.signs box36653_11_gram438_run0 0 0 0 8 (124518222493661) false = box36653_11_gram438_left := by decide +kernel

private def box36653_11_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram438_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram438_right : Option (Grid 11) := box36653_11_gram438_rightRows.map Grid.ofRows
private theorem box36653_11_gram438_right_eq : splitChild? row36653Orientation.signs box36653_11_gram438_run0 0 0 0 8 (124518222493661) true = box36653_11_gram438_right := by decide +kernel

private def box36653_11_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram438_left.bind (run row36653Orientation.signs 8 0x64a0a08361208210a685a38461846052658043808150))).map Grid.toRows)
private def box36653_11_gram439_run0 : Option (Grid 11) := box36653_11_gram439_run0Rows.map Grid.ofRows
private theorem box36653_11_gram439_run0_eq : (box36653_11_gram438_left.bind (run row36653Orientation.signs 8 0x64a0a08361208210a685a38461846052658043808150)) = box36653_11_gram439_run0 := by decide +kernel

private def box36653_11_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram439_run0.bind (run row36653Orientation.signs 3 0x64a0a0836120))).map Grid.toRows)
private def box36653_11_gram439_run8 : Option (Grid 11) := box36653_11_gram439_run8Rows.map Grid.ofRows
private theorem box36653_11_gram439_run8_eq : (box36653_11_gram439_run0.bind (run row36653Orientation.signs 3 0x64a0a0836120)) = box36653_11_gram439_run8 := by decide +kernel

private theorem box36653_11_gram439_run : box36653_11_gram438_left.bind (run row36653Orientation.signs 11 0x64a0a08361208210a685a38461846052658043808150) = box36653_11_gram439_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64a0a08361208210a685a38461846052658043808150 box36653_11_gram439_run0_eq (box36653_11_gram439_run8_eq)

private def box36653_11_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram439_run8 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram439_left : Option (Grid 11) := box36653_11_gram439_leftRows.map Grid.ofRows
private theorem box36653_11_gram439_left_eq : splitChild? row36653Orientation.signs box36653_11_gram439_run8 0 0 0 5 (136994537865100) false = box36653_11_gram439_left := by decide +kernel

private def box36653_11_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram439_run8 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram439_right : Option (Grid 11) := box36653_11_gram439_rightRows.map Grid.ofRows
private theorem box36653_11_gram439_right_eq : splitChild? row36653Orientation.signs box36653_11_gram439_run8 0 0 0 5 (136994537865100) true = box36653_11_gram439_right := by decide +kernel

private def box36653_11_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram439_left.bind (run row36653Orientation.signs 8 0x534154a03150532053a8a083a342421032104286a285a054a05264315480318082508150))).map Grid.toRows)
private def box36653_11_gram440_run0 : Option (Grid 11) := box36653_11_gram440_run0Rows.map Grid.ofRows
private theorem box36653_11_gram440_run0_eq : (box36653_11_gram439_left.bind (run row36653Orientation.signs 8 0x534154a03150532053a8a083a342421032104286a285a054a05264315480318082508150)) = box36653_11_gram440_run0 := by decide +kernel

private def box36653_11_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram440_run0.bind (run row36653Orientation.signs 8 0x534154a03150532053a8a083a342421032104286))).map Grid.toRows)
private def box36653_11_gram440_run8 : Option (Grid 11) := box36653_11_gram440_run8Rows.map Grid.ofRows
private theorem box36653_11_gram440_run8_eq : (box36653_11_gram440_run0.bind (run row36653Orientation.signs 8 0x534154a03150532053a8a083a342421032104286)) = box36653_11_gram440_run8 := by decide +kernel

private def box36653_11_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram440_run8.bind (run row36653Orientation.signs 2 0x534154a0))).map Grid.toRows)
private def box36653_11_gram440_run16 : Option (Grid 11) := box36653_11_gram440_run16Rows.map Grid.ofRows
private theorem box36653_11_gram440_run16_eq : (box36653_11_gram440_run8.bind (run row36653Orientation.signs 2 0x534154a0)) = box36653_11_gram440_run16 := by decide +kernel

private theorem box36653_11_gram440_run : box36653_11_gram439_left.bind (run row36653Orientation.signs 18 0x534154a03150532053a8a083a342421032104286a285a054a05264315480318082508150) = box36653_11_gram440_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x534154a03150532053a8a083a342421032104286a285a054a05264315480318082508150 box36653_11_gram440_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x534154a03150532053a8a083a342421032104286 box36653_11_gram440_run8_eq (box36653_11_gram440_run16_eq))

def box36653_11_gram440 : Tree 11 := .close 18 0x534154a03150532053a8a083a342421032104286a285a054a05264315480318082508150
private theorem box36653_11_gram440_checked : box36653_11_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram439_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram440_run (by decide +kernel)

private def box36653_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram439_right.bind (run row36653Orientation.signs 8 0xa450541040a5a0835480a3604085a0546052405165805480))).map Grid.toRows)
private def box36653_11_gram441_run0 : Option (Grid 11) := box36653_11_gram441_run0Rows.map Grid.ofRows
private theorem box36653_11_gram441_run0_eq : (box36653_11_gram439_right.bind (run row36653Orientation.signs 8 0xa450541040a5a0835480a3604085a0546052405165805480)) = box36653_11_gram441_run0 := by decide +kernel

private def box36653_11_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram441_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083))).map Grid.toRows)
private def box36653_11_gram441_run8 : Option (Grid 11) := box36653_11_gram441_run8Rows.map Grid.ofRows
private theorem box36653_11_gram441_run8_eq : (box36653_11_gram441_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083)) = box36653_11_gram441_run8 := by decide +kernel

private theorem box36653_11_gram441_run : box36653_11_gram439_right.bind (run row36653Orientation.signs 12 0xa450541040a5a0835480a3604085a0546052405165805480) = box36653_11_gram441_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa450541040a5a0835480a3604085a0546052405165805480 box36653_11_gram441_run0_eq (box36653_11_gram441_run8_eq)

def box36653_11_gram441 : Tree 11 := .close 12 0xa450541040a5a0835480a3604085a0546052405165805480
private theorem box36653_11_gram441_checked : box36653_11_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram439_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram441_run (by decide +kernel)

def box36653_11_gram439 : Tree 11 := .split 11 0x64a0a08361208210a685a38461846052658043808150 0 5 (136994537865100) box36653_11_gram440 box36653_11_gram441
private theorem box36653_11_gram439_checked : box36653_11_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram438_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram439_run box36653_11_gram439_left_eq box36653_11_gram439_right_eq box36653_11_gram440_checked box36653_11_gram441_checked

private def box36653_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram438_right.bind (run row36653Orientation.signs 8 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a6854085a384a054a0836052658054804380))).map Grid.toRows)
private def box36653_11_gram442_run0 : Option (Grid 11) := box36653_11_gram442_run0Rows.map Grid.ofRows
private theorem box36653_11_gram442_run0_eq : (box36653_11_gram438_right.bind (run row36653Orientation.signs 8 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a6854085a384a054a0836052658054804380)) = box36653_11_gram442_run0 := by decide +kernel

private def box36653_11_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram442_run0.bind (run row36653Orientation.signs 8 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a685))).map Grid.toRows)
private def box36653_11_gram442_run8 : Option (Grid 11) := box36653_11_gram442_run8Rows.map Grid.ofRows
private theorem box36653_11_gram442_run8_eq : (box36653_11_gram442_run0.bind (run row36653Orientation.signs 8 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a685)) = box36653_11_gram442_run8 := by decide +kernel

private def box36653_11_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram442_run8.bind (run row36653Orientation.signs 8 0x6543653254a053603260a45063504350541053a843a640a5a685))).map Grid.toRows)
private def box36653_11_gram442_run16 : Option (Grid 11) := box36653_11_gram442_run16Rows.map Grid.ofRows
private theorem box36653_11_gram442_run16_eq : (box36653_11_gram442_run8.bind (run row36653Orientation.signs 8 0x6543653254a053603260a45063504350541053a843a640a5a685)) = box36653_11_gram442_run16 := by decide +kernel

private def box36653_11_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram442_run16.bind (run row36653Orientation.signs 5 0x6543653254a053603260))).map Grid.toRows)
private def box36653_11_gram442_run24 : Option (Grid 11) := box36653_11_gram442_run24Rows.map Grid.ofRows
private theorem box36653_11_gram442_run24_eq : (box36653_11_gram442_run16.bind (run row36653Orientation.signs 5 0x6543653254a053603260)) = box36653_11_gram442_run24 := by decide +kernel

private theorem box36653_11_gram442_run : box36653_11_gram438_right.bind (run row36653Orientation.signs 29 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a6854085a384a054a0836052658054804380) = box36653_11_gram442_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a6854085a384a054a0836052658054804380 box36653_11_gram442_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a685 box36653_11_gram442_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x6543653254a053603260a45063504350541053a843a640a5a685 box36653_11_gram442_run16_eq (box36653_11_gram442_run24_eq)))

def box36653_11_gram442 : Tree 11 := .close 29 0x6543653254a053603260a45063504350541053a843a640a5a685a054a083a3605360652053205410a6854085a384a054a0836052658054804380
private theorem box36653_11_gram442_checked : box36653_11_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram438_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram442_run (by decide +kernel)

def box36653_11_gram438 : Tree 11 := .split 6 0xa052a2858210408540512150 0 8 (124518222493661) box36653_11_gram439 box36653_11_gram442
private theorem box36653_11_gram438_checked : box36653_11_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram430_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram438_run box36653_11_gram438_left_eq box36653_11_gram438_right_eq box36653_11_gram439_checked box36653_11_gram442_checked

def box36653_11_gram430 : Tree 11 := .split 0 0x0 0 5 (124518222493661) box36653_11_gram431 box36653_11_gram438
private theorem box36653_11_gram430_checked : box36653_11_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram429_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram430_run box36653_11_gram430_left_eq box36653_11_gram430_right_eq box36653_11_gram431_checked box36653_11_gram438_checked

private theorem box36653_11_gram443_run : box36653_11_gram429_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram429_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram429_right

private def box36653_11_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram429_right 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram443_left : Option (Grid 11) := box36653_11_gram443_leftRows.map Grid.ofRows
private theorem box36653_11_gram443_left_eq : splitChild? row36653Orientation.signs box36653_11_gram429_right 0 0 0 5 (124518222493661) false = box36653_11_gram443_left := by decide +kernel

private def box36653_11_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram429_right 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram443_right : Option (Grid 11) := box36653_11_gram443_rightRows.map Grid.ofRows
private theorem box36653_11_gram443_right_eq : splitChild? row36653Orientation.signs box36653_11_gram429_right 0 0 0 5 (124518222493661) true = box36653_11_gram443_right := by decide +kernel

private def box36653_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram443_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram444_run0 : Option (Grid 11) := box36653_11_gram444_run0Rows.map Grid.ofRows
private theorem box36653_11_gram444_run0_eq : (box36653_11_gram443_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram444_run0 := by decide +kernel

private theorem box36653_11_gram444_run : box36653_11_gram443_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram444_run0 :=
  box36653_11_gram444_run0_eq

private def box36653_11_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram444_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram444_left : Option (Grid 11) := box36653_11_gram444_leftRows.map Grid.ofRows
private theorem box36653_11_gram444_left_eq : splitChild? row36653Orientation.signs box36653_11_gram444_run0 0 0 0 8 (124518222493661) false = box36653_11_gram444_left := by decide +kernel

private def box36653_11_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram444_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram444_right : Option (Grid 11) := box36653_11_gram444_rightRows.map Grid.ofRows
private theorem box36653_11_gram444_right_eq : splitChild? row36653Orientation.signs box36653_11_gram444_run0 0 0 0 8 (124518222493661) true = box36653_11_gram444_right := by decide +kernel

private def box36653_11_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram444_left.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_11_gram445_run0 : Option (Grid 11) := box36653_11_gram445_run0Rows.map Grid.ofRows
private theorem box36653_11_gram445_run0_eq : (box36653_11_gram444_left.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_11_gram445_run0 := by decide +kernel

private theorem box36653_11_gram445_run : box36653_11_gram444_left.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_11_gram445_run0 :=
  box36653_11_gram445_run0_eq

private def box36653_11_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram445_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram445_left : Option (Grid 11) := box36653_11_gram445_leftRows.map Grid.ofRows
private theorem box36653_11_gram445_left_eq : splitChild? row36653Orientation.signs box36653_11_gram445_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram445_left := by decide +kernel

private def box36653_11_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram445_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram445_right : Option (Grid 11) := box36653_11_gram445_rightRows.map Grid.ofRows
private theorem box36653_11_gram445_right_eq : splitChild? row36653Orientation.signs box36653_11_gram445_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram445_right := by decide +kernel

private def box36653_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram445_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a052a321a285a18531808150))).map Grid.toRows)
private def box36653_11_gram446_run0 : Option (Grid 11) := box36653_11_gram446_run0Rows.map Grid.ofRows
private theorem box36653_11_gram446_run0_eq : (box36653_11_gram445_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a052a321a285a18531808150)) = box36653_11_gram446_run0 := by decide +kernel

private def box36653_11_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram446_run0.bind (run row36653Orientation.signs 3 0xa85050a880a5))).map Grid.toRows)
private def box36653_11_gram446_run8 : Option (Grid 11) := box36653_11_gram446_run8Rows.map Grid.ofRows
private theorem box36653_11_gram446_run8_eq : (box36653_11_gram446_run0.bind (run row36653Orientation.signs 3 0xa85050a880a5)) = box36653_11_gram446_run8 := by decide +kernel

private theorem box36653_11_gram446_run : box36653_11_gram445_left.bind (run row36653Orientation.signs 11 0xa85050a880a5a085a083a052a321a285a18531808150) = box36653_11_gram446_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa85050a880a5a085a083a052a321a285a18531808150 box36653_11_gram446_run0_eq (box36653_11_gram446_run8_eq)

def box36653_11_gram446 : Tree 11 := .close 11 0xa85050a880a5a085a083a052a321a285a18531808150
private theorem box36653_11_gram446_checked : box36653_11_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram445_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram446_run (by decide +kernel)

private def box36653_11_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram445_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180a08531808150))).map Grid.toRows)
private def box36653_11_gram447_run0 : Option (Grid 11) := box36653_11_gram447_run0Rows.map Grid.ofRows
private theorem box36653_11_gram447_run0_eq : (box36653_11_gram445_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180a08531808150)) = box36653_11_gram447_run0 := by decide +kernel

private theorem box36653_11_gram447_run : box36653_11_gram445_right.bind (run row36653Orientation.signs 7 0x80a5a083a321a180a08531808150) = box36653_11_gram447_run0 :=
  box36653_11_gram447_run0_eq

def box36653_11_gram447 : Tree 11 := .close 7 0x80a5a083a321a180a08531808150
private theorem box36653_11_gram447_checked : box36653_11_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram445_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram447_run (by decide +kernel)

def box36653_11_gram445 : Tree 11 := .split 4 0xa052a28582108150 5 8 (-112041907122223) box36653_11_gram446 box36653_11_gram447
private theorem box36653_11_gram445_checked : box36653_11_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram444_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram445_run box36653_11_gram445_left_eq box36653_11_gram445_right_eq box36653_11_gram446_checked box36653_11_gram447_checked

private def box36653_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram444_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_11_gram448_run0 : Option (Grid 11) := box36653_11_gram448_run0Rows.map Grid.ofRows
private theorem box36653_11_gram448_run0_eq : (box36653_11_gram444_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_11_gram448_run0 := by decide +kernel

private theorem box36653_11_gram448_run : box36653_11_gram444_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_11_gram448_run0 :=
  box36653_11_gram448_run0_eq

private def box36653_11_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram448_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram448_left : Option (Grid 11) := box36653_11_gram448_leftRows.map Grid.ofRows
private theorem box36653_11_gram448_left_eq : splitChild? row36653Orientation.signs box36653_11_gram448_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram448_left := by decide +kernel

private def box36653_11_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram448_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram448_right : Option (Grid 11) := box36653_11_gram448_rightRows.map Grid.ofRows
private theorem box36653_11_gram448_right_eq : splitChild? row36653Orientation.signs box36653_11_gram448_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram448_right := by decide +kernel

private def box36653_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram448_left.bind (run row36653Orientation.signs 8 0x80535380532053a83251a3213150a12053a8a083a052a3215310a285a18531808150))).map Grid.toRows)
private def box36653_11_gram449_run0 : Option (Grid 11) := box36653_11_gram449_run0Rows.map Grid.ofRows
private theorem box36653_11_gram449_run0_eq : (box36653_11_gram448_left.bind (run row36653Orientation.signs 8 0x80535380532053a83251a3213150a12053a8a083a052a3215310a285a18531808150)) = box36653_11_gram449_run0 := by decide +kernel

private def box36653_11_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram449_run0.bind (run row36653Orientation.signs 8 0x80535380532053a83251a3213150a12053a8))).map Grid.toRows)
private def box36653_11_gram449_run8 : Option (Grid 11) := box36653_11_gram449_run8Rows.map Grid.ofRows
private theorem box36653_11_gram449_run8_eq : (box36653_11_gram449_run0.bind (run row36653Orientation.signs 8 0x80535380532053a83251a3213150a12053a8)) = box36653_11_gram449_run8 := by decide +kernel

private def box36653_11_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram449_run8.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_11_gram449_run16 : Option (Grid 11) := box36653_11_gram449_run16Rows.map Grid.ofRows
private theorem box36653_11_gram449_run16_eq : (box36653_11_gram449_run8.bind (run row36653Orientation.signs 1 0x8053)) = box36653_11_gram449_run16 := by decide +kernel

private theorem box36653_11_gram449_run : box36653_11_gram448_left.bind (run row36653Orientation.signs 17 0x80535380532053a83251a3213150a12053a8a083a052a3215310a285a18531808150) = box36653_11_gram449_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80535380532053a83251a3213150a12053a8a083a052a3215310a285a18531808150 box36653_11_gram449_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80535380532053a83251a3213150a12053a8 box36653_11_gram449_run8_eq (box36653_11_gram449_run16_eq))

def box36653_11_gram449 : Tree 11 := .close 17 0x80535380532053a83251a3213150a12053a8a083a052a3215310a285a18531808150
private theorem box36653_11_gram449_checked : box36653_11_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram448_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram449_run (by decide +kernel)

private def box36653_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram448_right.bind (run row36653Orientation.signs 8 0xa085a083a051a3213150a12053a8a083a052a3215310a285a18531808150))).map Grid.toRows)
private def box36653_11_gram450_run0 : Option (Grid 11) := box36653_11_gram450_run0Rows.map Grid.ofRows
private theorem box36653_11_gram450_run0_eq : (box36653_11_gram448_right.bind (run row36653Orientation.signs 8 0xa085a083a051a3213150a12053a8a083a052a3215310a285a18531808150)) = box36653_11_gram450_run0 := by decide +kernel

private def box36653_11_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram450_run0.bind (run row36653Orientation.signs 7 0xa085a083a051a3213150a12053a8))).map Grid.toRows)
private def box36653_11_gram450_run8 : Option (Grid 11) := box36653_11_gram450_run8Rows.map Grid.ofRows
private theorem box36653_11_gram450_run8_eq : (box36653_11_gram450_run0.bind (run row36653Orientation.signs 7 0xa085a083a051a3213150a12053a8)) = box36653_11_gram450_run8 := by decide +kernel

private theorem box36653_11_gram450_run : box36653_11_gram448_right.bind (run row36653Orientation.signs 15 0xa085a083a051a3213150a12053a8a083a052a3215310a285a18531808150) = box36653_11_gram450_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa085a083a051a3213150a12053a8a083a052a3215310a285a18531808150 box36653_11_gram450_run0_eq (box36653_11_gram450_run8_eq)

def box36653_11_gram450 : Tree 11 := .close 15 0xa085a083a051a3213150a12053a8a083a052a3215310a285a18531808150
private theorem box36653_11_gram450_checked : box36653_11_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram448_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram450_run (by decide +kernel)

def box36653_11_gram448 : Tree 11 := .split 2 0x82108150 5 8 (-112041907122223) box36653_11_gram449 box36653_11_gram450
private theorem box36653_11_gram448_checked : box36653_11_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram444_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram448_run box36653_11_gram448_left_eq box36653_11_gram448_right_eq box36653_11_gram449_checked box36653_11_gram450_checked

def box36653_11_gram444 : Tree 11 := .split 1 0x2150 0 8 (124518222493661) box36653_11_gram445 box36653_11_gram448
private theorem box36653_11_gram444_checked : box36653_11_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram443_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram444_run box36653_11_gram444_left_eq box36653_11_gram444_right_eq box36653_11_gram445_checked box36653_11_gram448_checked

private def box36653_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram443_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_11_gram451_run0 : Option (Grid 11) := box36653_11_gram451_run0Rows.map Grid.ofRows
private theorem box36653_11_gram451_run0_eq : (box36653_11_gram443_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_11_gram451_run0 := by decide +kernel

private theorem box36653_11_gram451_run : box36653_11_gram443_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_11_gram451_run0 :=
  box36653_11_gram451_run0_eq

private def box36653_11_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram451_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram451_left : Option (Grid 11) := box36653_11_gram451_leftRows.map Grid.ofRows
private theorem box36653_11_gram451_left_eq : splitChild? row36653Orientation.signs box36653_11_gram451_run0 0 0 0 8 (124518222493661) false = box36653_11_gram451_left := by decide +kernel

private def box36653_11_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram451_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram451_right : Option (Grid 11) := box36653_11_gram451_rightRows.map Grid.ofRows
private theorem box36653_11_gram451_right_eq : splitChild? row36653Orientation.signs box36653_11_gram451_run0 0 0 0 8 (124518222493661) true = box36653_11_gram451_right := by decide +kernel

private def box36653_11_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram451_left.bind (run row36653Orientation.signs 3 0x821043808150))).map Grid.toRows)
private def box36653_11_gram452_run0 : Option (Grid 11) := box36653_11_gram452_run0Rows.map Grid.ofRows
private theorem box36653_11_gram452_run0_eq : (box36653_11_gram451_left.bind (run row36653Orientation.signs 3 0x821043808150)) = box36653_11_gram452_run0 := by decide +kernel

private theorem box36653_11_gram452_run : box36653_11_gram451_left.bind (run row36653Orientation.signs 3 0x821043808150) = box36653_11_gram452_run0 :=
  box36653_11_gram452_run0_eq

private def box36653_11_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram452_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram452_left : Option (Grid 11) := box36653_11_gram452_leftRows.map Grid.ofRows
private theorem box36653_11_gram452_left_eq : splitChild? row36653Orientation.signs box36653_11_gram452_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram452_left := by decide +kernel

private def box36653_11_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram452_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram452_right : Option (Grid 11) := box36653_11_gram452_rightRows.map Grid.ofRows
private theorem box36653_11_gram452_right_eq : splitChild? row36653Orientation.signs box36653_11_gram452_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram452_right := by decide +kernel

private def box36653_11_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram452_left.bind (run row36653Orientation.signs 3 0xa052a285a185))).map Grid.toRows)
private def box36653_11_gram453_run0 : Option (Grid 11) := box36653_11_gram453_run0Rows.map Grid.ofRows
private theorem box36653_11_gram453_run0_eq : (box36653_11_gram452_left.bind (run row36653Orientation.signs 3 0xa052a285a185)) = box36653_11_gram453_run0 := by decide +kernel

private theorem box36653_11_gram453_run : box36653_11_gram452_left.bind (run row36653Orientation.signs 3 0xa052a285a185) = box36653_11_gram453_run0 :=
  box36653_11_gram453_run0_eq

private def box36653_11_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram453_run0 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram453_left : Option (Grid 11) := box36653_11_gram453_leftRows.map Grid.ofRows
private theorem box36653_11_gram453_left_eq : splitChild? row36653Orientation.signs box36653_11_gram453_run0 0 0 0 5 (136994537865100) false = box36653_11_gram453_left := by decide +kernel

private def box36653_11_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram453_run0 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram453_right : Option (Grid 11) := box36653_11_gram453_rightRows.map Grid.ofRows
private theorem box36653_11_gram453_right_eq : splitChild? row36653Orientation.signs box36653_11_gram453_run0 0 0 0 5 (136994537865100) true = box36653_11_gram453_right := by decide +kernel

private def box36653_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram453_left.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a285a185a083a3213180825081502150))).map Grid.toRows)
private def box36653_11_gram454_run0 : Option (Grid 11) := box36653_11_gram454_run0Rows.map Grid.ofRows
private theorem box36653_11_gram454_run0_eq : (box36653_11_gram453_left.bind (run row36653Orientation.signs 8 0xa085a083a051a321a120a285a185a083a3213180825081502150)) = box36653_11_gram454_run0 := by decide +kernel

private def box36653_11_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram454_run0.bind (run row36653Orientation.signs 5 0xa085a083a051a321a120))).map Grid.toRows)
private def box36653_11_gram454_run8 : Option (Grid 11) := box36653_11_gram454_run8Rows.map Grid.ofRows
private theorem box36653_11_gram454_run8_eq : (box36653_11_gram454_run0.bind (run row36653Orientation.signs 5 0xa085a083a051a321a120)) = box36653_11_gram454_run8 := by decide +kernel

private theorem box36653_11_gram454_run : box36653_11_gram453_left.bind (run row36653Orientation.signs 13 0xa085a083a051a321a120a285a185a083a3213180825081502150) = box36653_11_gram454_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a083a051a321a120a285a185a083a3213180825081502150 box36653_11_gram454_run0_eq (box36653_11_gram454_run8_eq)

def box36653_11_gram454 : Tree 11 := .close 13 0xa085a083a051a321a120a285a185a083a3213180825081502150
private theorem box36653_11_gram454_checked : box36653_11_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram453_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram454_run (by decide +kernel)

private def box36653_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram453_right.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8a285a1854085a3213180825081502150))).map Grid.toRows)
private def box36653_11_gram455_run0 : Option (Grid 11) := box36653_11_gram455_run0Rows.map Grid.ofRows
private theorem box36653_11_gram455_run0_eq : (box36653_11_gram453_right.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8a285a1854085a3213180825081502150)) = box36653_11_gram455_run0 := by decide +kernel

private def box36653_11_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram455_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8))).map Grid.toRows)
private def box36653_11_gram455_run8 : Option (Grid 11) := box36653_11_gram455_run8Rows.map Grid.ofRows
private theorem box36653_11_gram455_run8_eq : (box36653_11_gram455_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8)) = box36653_11_gram455_run8 := by decide +kernel

private def box36653_11_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram455_run8.bind (run row36653Orientation.signs 7 0x30a880a5a085a354a054a0835431))).map Grid.toRows)
private def box36653_11_gram455_run16 : Option (Grid 11) := box36653_11_gram455_run16Rows.map Grid.ofRows
private theorem box36653_11_gram455_run16_eq : (box36653_11_gram455_run8.bind (run row36653Orientation.signs 7 0x30a880a5a085a354a054a0835431)) = box36653_11_gram455_run16 := by decide +kernel

private theorem box36653_11_gram455_run : box36653_11_gram453_right.bind (run row36653Orientation.signs 23 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8a285a1854085a3213180825081502150) = box36653_11_gram455_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8a285a1854085a3213180825081502150 box36653_11_gram455_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8 box36653_11_gram455_run8_eq (box36653_11_gram455_run16_eq))

def box36653_11_gram455 : Tree 11 := .close 23 0x30a880a5a085a354a054a0835431a32154805380438053203120321053a8a285a1854085a3213180825081502150
private theorem box36653_11_gram455_checked : box36653_11_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram453_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram455_run (by decide +kernel)

def box36653_11_gram453 : Tree 11 := .split 3 0xa052a285a185 0 5 (136994537865100) box36653_11_gram454 box36653_11_gram455
private theorem box36653_11_gram453_checked : box36653_11_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram452_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram453_run box36653_11_gram453_left_eq box36653_11_gram453_right_eq box36653_11_gram454_checked box36653_11_gram455_checked

private def box36653_11_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram452_right.bind (run row36653Orientation.signs 4 0xa285a18582508150))).map Grid.toRows)
private def box36653_11_gram456_run0 : Option (Grid 11) := box36653_11_gram456_run0Rows.map Grid.ofRows
private theorem box36653_11_gram456_run0_eq : (box36653_11_gram452_right.bind (run row36653Orientation.signs 4 0xa285a18582508150)) = box36653_11_gram456_run0 := by decide +kernel

private theorem box36653_11_gram456_run : box36653_11_gram452_right.bind (run row36653Orientation.signs 4 0xa285a18582508150) = box36653_11_gram456_run0 :=
  box36653_11_gram456_run0_eq

private def box36653_11_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram456_run0 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram456_left : Option (Grid 11) := box36653_11_gram456_leftRows.map Grid.ofRows
private theorem box36653_11_gram456_left_eq : splitChild? row36653Orientation.signs box36653_11_gram456_run0 0 0 0 5 (136994537865100) false = box36653_11_gram456_left := by decide +kernel

private def box36653_11_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram456_run0 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram456_right : Option (Grid 11) := box36653_11_gram456_rightRows.map Grid.ofRows
private theorem box36653_11_gram456_right_eq : splitChild? row36653Orientation.signs box36653_11_gram456_run0 0 0 0 5 (136994537865100) true = box36653_11_gram456_right := by decide +kernel

private def box36653_11_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram456_left.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083a0524081a321318081502150))).map Grid.toRows)
private def box36653_11_gram457_run0 : Option (Grid 11) := box36653_11_gram457_run0Rows.map Grid.ofRows
private theorem box36653_11_gram457_run0_eq : (box36653_11_gram456_left.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a083a0524081a321318081502150)) = box36653_11_gram457_run0 := by decide +kernel

private def box36653_11_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram457_run0.bind (run row36653Orientation.signs 3 0x83a0a380a340))).map Grid.toRows)
private def box36653_11_gram457_run8 : Option (Grid 11) := box36653_11_gram457_run8Rows.map Grid.ofRows
private theorem box36653_11_gram457_run8_eq : (box36653_11_gram457_run0.bind (run row36653Orientation.signs 3 0x83a0a380a340)) = box36653_11_gram457_run8 := by decide +kernel

private theorem box36653_11_gram457_run : box36653_11_gram456_left.bind (run row36653Orientation.signs 11 0x83a0a380a340a085a083a0524081a321318081502150) = box36653_11_gram457_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x83a0a380a340a085a083a0524081a321318081502150 box36653_11_gram457_run0_eq (box36653_11_gram457_run8_eq)

def box36653_11_gram457 : Tree 11 := .close 11 0x83a0a380a340a085a083a0524081a321318081502150
private theorem box36653_11_gram457_checked : box36653_11_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram456_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram457_run (by decide +kernel)

private def box36653_11_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram456_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a321318081502150))).map Grid.toRows)
private def box36653_11_gram458_run0 : Option (Grid 11) := box36653_11_gram458_run0Rows.map Grid.ofRows
private theorem box36653_11_gram458_run0_eq : (box36653_11_gram456_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a321318081502150)) = box36653_11_gram458_run0 := by decide +kernel

private def box36653_11_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram458_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram458_run8 : Option (Grid 11) := box36653_11_gram458_run8Rows.map Grid.ofRows
private theorem box36653_11_gram458_run8_eq : (box36653_11_gram458_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram458_run8 := by decide +kernel

private theorem box36653_11_gram458_run : box36653_11_gram456_right.bind (run row36653Orientation.signs 9 0xa083a340a085a083a052a321318081502150) = box36653_11_gram458_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a083a052a321318081502150 box36653_11_gram458_run0_eq (box36653_11_gram458_run8_eq)

def box36653_11_gram458 : Tree 11 := .close 9 0xa083a340a085a083a052a321318081502150
private theorem box36653_11_gram458_checked : box36653_11_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram456_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram458_run (by decide +kernel)

def box36653_11_gram456 : Tree 11 := .split 4 0xa285a18582508150 0 5 (136994537865100) box36653_11_gram457 box36653_11_gram458
private theorem box36653_11_gram456_checked : box36653_11_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram452_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram456_run box36653_11_gram456_left_eq box36653_11_gram456_right_eq box36653_11_gram457_checked box36653_11_gram458_checked

def box36653_11_gram452 : Tree 11 := .split 3 0x821043808150 5 8 (-112041907122223) box36653_11_gram453 box36653_11_gram456
private theorem box36653_11_gram452_checked : box36653_11_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram451_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram452_run box36653_11_gram452_left_eq box36653_11_gram452_right_eq box36653_11_gram453_checked box36653_11_gram456_checked

private def box36653_11_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram451_right.bind (run row36653Orientation.signs 6 0xa38443805310408531808150))).map Grid.toRows)
private def box36653_11_gram459_run0 : Option (Grid 11) := box36653_11_gram459_run0Rows.map Grid.ofRows
private theorem box36653_11_gram459_run0_eq : (box36653_11_gram451_right.bind (run row36653Orientation.signs 6 0xa38443805310408531808150)) = box36653_11_gram459_run0 := by decide +kernel

private theorem box36653_11_gram459_run : box36653_11_gram451_right.bind (run row36653Orientation.signs 6 0xa38443805310408531808150) = box36653_11_gram459_run0 :=
  box36653_11_gram459_run0_eq

private def box36653_11_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram459_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram459_left : Option (Grid 11) := box36653_11_gram459_leftRows.map Grid.ofRows
private theorem box36653_11_gram459_left_eq : splitChild? row36653Orientation.signs box36653_11_gram459_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram459_left := by decide +kernel

private def box36653_11_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram459_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram459_right : Option (Grid 11) := box36653_11_gram459_rightRows.map Grid.ofRows
private theorem box36653_11_gram459_right_eq : splitChild? row36653Orientation.signs box36653_11_gram459_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram459_right := by decide +kernel

private def box36653_11_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram459_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454314380536053a840856052658031808150))).map Grid.toRows)
private def box36653_11_gram460_run0 : Option (Grid 11) := box36653_11_gram460_run0Rows.map Grid.ofRows
private theorem box36653_11_gram460_run0_eq : (box36653_11_gram459_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a35454314380536053a840856052658031808150)) = box36653_11_gram460_run0 := by decide +kernel

private def box36653_11_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram460_run0.bind (run row36653Orientation.signs 6 0x53213250315053a8a3545431))).map Grid.toRows)
private def box36653_11_gram460_run8 : Option (Grid 11) := box36653_11_gram460_run8Rows.map Grid.ofRows
private theorem box36653_11_gram460_run8_eq : (box36653_11_gram460_run0.bind (run row36653Orientation.signs 6 0x53213250315053a8a3545431)) = box36653_11_gram460_run8 := by decide +kernel

private theorem box36653_11_gram460_run : box36653_11_gram459_left.bind (run row36653Orientation.signs 14 0x53213250315053a8a35454314380536053a840856052658031808150) = box36653_11_gram460_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53213250315053a8a35454314380536053a840856052658031808150 box36653_11_gram460_run0_eq (box36653_11_gram460_run8_eq)

def box36653_11_gram460 : Tree 11 := .close 14 0x53213250315053a8a35454314380536053a840856052658031808150
private theorem box36653_11_gram460_checked : box36653_11_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram459_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram460_run (by decide +kernel)

private def box36653_11_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram459_right.bind (run row36653Orientation.signs 4 0x605265a853a8a643))).map Grid.toRows)
private def box36653_11_gram461_run0 : Option (Grid 11) := box36653_11_gram461_run0Rows.map Grid.ofRows
private theorem box36653_11_gram461_run0_eq : (box36653_11_gram459_right.bind (run row36653Orientation.signs 4 0x605265a853a8a643)) = box36653_11_gram461_run0 := by decide +kernel

private theorem box36653_11_gram461_run : box36653_11_gram459_right.bind (run row36653Orientation.signs 4 0x605265a853a8a643) = box36653_11_gram461_run0 :=
  box36653_11_gram461_run0_eq

private def box36653_11_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram461_run0 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram461_left : Option (Grid 11) := box36653_11_gram461_leftRows.map Grid.ofRows
private theorem box36653_11_gram461_left_eq : splitChild? row36653Orientation.signs box36653_11_gram461_run0 0 0 0 5 (136994537865100) false = box36653_11_gram461_left := by decide +kernel

private def box36653_11_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram461_run0 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram461_right : Option (Grid 11) := box36653_11_gram461_rightRows.map Grid.ofRows
private theorem box36653_11_gram461_right_eq : splitChild? row36653Orientation.signs box36653_11_gram461_run0 0 0 0 5 (136994537865100) true = box36653_11_gram461_right := by decide +kernel

private def box36653_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram461_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380318053608150))).map Grid.toRows)
private def box36653_11_gram462_run0 : Option (Grid 11) := box36653_11_gram462_run0Rows.map Grid.ofRows
private theorem box36653_11_gram462_run0_eq : (box36653_11_gram461_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380318053608150)) = box36653_11_gram462_run0 := by decide +kernel

private theorem box36653_11_gram462_run : box36653_11_gram461_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380318053608150) = box36653_11_gram462_run0 :=
  box36653_11_gram462_run0_eq

def box36653_11_gram462 : Tree 11 := .close 7 0x53a8a35454315380318053608150
private theorem box36653_11_gram462_checked : box36653_11_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram461_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram462_run (by decide +kernel)

private def box36653_11_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram461_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3545431318053608150))).map Grid.toRows)
private def box36653_11_gram463_run0 : Option (Grid 11) := box36653_11_gram463_run0Rows.map Grid.ofRows
private theorem box36653_11_gram463_run0_eq : (box36653_11_gram461_right.bind (run row36653Orientation.signs 8 0x53213250315053a8a3545431318053608150)) = box36653_11_gram463_run0 := by decide +kernel

private def box36653_11_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram463_run0.bind (run row36653Orientation.signs 1 0x5321))).map Grid.toRows)
private def box36653_11_gram463_run8 : Option (Grid 11) := box36653_11_gram463_run8Rows.map Grid.ofRows
private theorem box36653_11_gram463_run8_eq : (box36653_11_gram463_run0.bind (run row36653Orientation.signs 1 0x5321)) = box36653_11_gram463_run8 := by decide +kernel

private theorem box36653_11_gram463_run : box36653_11_gram461_right.bind (run row36653Orientation.signs 9 0x53213250315053a8a3545431318053608150) = box36653_11_gram463_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53213250315053a8a3545431318053608150 box36653_11_gram463_run0_eq (box36653_11_gram463_run8_eq)

def box36653_11_gram463 : Tree 11 := .close 9 0x53213250315053a8a3545431318053608150
private theorem box36653_11_gram463_checked : box36653_11_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram461_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram463_run (by decide +kernel)

def box36653_11_gram461 : Tree 11 := .split 4 0x605265a853a8a643 0 5 (136994537865100) box36653_11_gram462 box36653_11_gram463
private theorem box36653_11_gram461_checked : box36653_11_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram459_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram461_run box36653_11_gram461_left_eq box36653_11_gram461_right_eq box36653_11_gram462_checked box36653_11_gram463_checked

def box36653_11_gram459 : Tree 11 := .split 6 0xa38443805310408531808150 5 8 (-112041907122223) box36653_11_gram460 box36653_11_gram461
private theorem box36653_11_gram459_checked : box36653_11_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram451_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram459_run box36653_11_gram459_left_eq box36653_11_gram459_right_eq box36653_11_gram460_checked box36653_11_gram461_checked

def box36653_11_gram451 : Tree 11 := .split 2 0x40512150 0 8 (124518222493661) box36653_11_gram452 box36653_11_gram459
private theorem box36653_11_gram451_checked : box36653_11_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram443_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram451_run box36653_11_gram451_left_eq box36653_11_gram451_right_eq box36653_11_gram452_checked box36653_11_gram459_checked

def box36653_11_gram443 : Tree 11 := .split 0 0x0 0 5 (124518222493661) box36653_11_gram444 box36653_11_gram451
private theorem box36653_11_gram443_checked : box36653_11_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram429_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram443_run box36653_11_gram443_left_eq box36653_11_gram443_right_eq box36653_11_gram444_checked box36653_11_gram451_checked

def box36653_11_gram429 : Tree 11 := .split 0 0x0 5 8 (-124518222493662) box36653_11_gram430 box36653_11_gram443
private theorem box36653_11_gram429_checked : box36653_11_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram421_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram429_run box36653_11_gram429_left_eq box36653_11_gram429_right_eq box36653_11_gram430_checked box36653_11_gram443_checked

def box36653_11_gram421 : Tree 11 := .split 0 0x0 5 8 (-149470853236540) box36653_11_gram422 box36653_11_gram429
private theorem box36653_11_gram421_checked : box36653_11_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram420_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram421_run box36653_11_gram421_left_eq box36653_11_gram421_right_eq box36653_11_gram422_checked box36653_11_gram429_checked

private def box36653_11_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram420_right.bind (run row36653Orientation.signs 3 0x815281308210))).map Grid.toRows)
private def box36653_11_gram464_run0 : Option (Grid 11) := box36653_11_gram464_run0Rows.map Grid.ofRows
private theorem box36653_11_gram464_run0_eq : (box36653_11_gram420_right.bind (run row36653Orientation.signs 3 0x815281308210)) = box36653_11_gram464_run0 := by decide +kernel

private theorem box36653_11_gram464_run : box36653_11_gram420_right.bind (run row36653Orientation.signs 3 0x815281308210) = box36653_11_gram464_run0 :=
  box36653_11_gram464_run0_eq

private def box36653_11_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram464_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram464_left : Option (Grid 11) := box36653_11_gram464_leftRows.map Grid.ofRows
private theorem box36653_11_gram464_left_eq : splitChild? row36653Orientation.signs box36653_11_gram464_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram464_left := by decide +kernel

private def box36653_11_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram464_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram464_right : Option (Grid 11) := box36653_11_gram464_rightRows.map Grid.ofRows
private theorem box36653_11_gram464_right_eq : splitChild? row36653Orientation.signs box36653_11_gram464_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram464_right := by decide +kernel

private def box36653_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram464_left.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a364605243808260326065206120641082a5a685a28540855062615260526580))).map Grid.toRows)
private def box36653_11_gram465_run0 : Option (Grid 11) := box36653_11_gram465_run0Rows.map Grid.ofRows
private theorem box36653_11_gram465_run0_eq : (box36653_11_gram464_left.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a364605243808260326065206120641082a5a685a28540855062615260526580)) = box36653_11_gram465_run0 := by decide +kernel

private def box36653_11_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run0.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a3646052438082603260652061206410))).map Grid.toRows)
private def box36653_11_gram465_run8 : Option (Grid 11) := box36653_11_gram465_run8Rows.map Grid.ofRows
private theorem box36653_11_gram465_run8_eq : (box36653_11_gram465_run0.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a3646052438082603260652061206410)) = box36653_11_gram465_run8 := by decide +kernel

private def box36653_11_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run8.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286))).map Grid.toRows)
private def box36653_11_gram465_run16 : Option (Grid 11) := box36653_11_gram465_run16Rows.map Grid.ofRows
private theorem box36653_11_gram465_run16_eq : (box36653_11_gram465_run8.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286)) = box36653_11_gram465_run16 := by decide +kernel

private def box36653_11_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run16.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a3425360))).map Grid.toRows)
private def box36653_11_gram465_run24 : Option (Grid 11) := box36653_11_gram465_run24Rows.map Grid.ofRows
private theorem box36653_11_gram465_run24_eq : (box36653_11_gram465_run16.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a3425360)) = box36653_11_gram465_run24 := by decide +kernel

private def box36653_11_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run24.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a4))).map Grid.toRows)
private def box36653_11_gram465_run32 : Option (Grid 11) := box36653_11_gram465_run32Rows.map Grid.ofRows
private theorem box36653_11_gram465_run32_eq : (box36653_11_gram465_run24.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a4)) = box36653_11_gram465_run32 := by decide +kernel

private def box36653_11_gram465_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run32.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a6436052543182603260))).map Grid.toRows)
private def box36653_11_gram465_run40 : Option (Grid 11) := box36653_11_gram465_run40Rows.map Grid.ofRows
private theorem box36653_11_gram465_run40_eq : (box36653_11_gram465_run32.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a6436052543182603260)) = box36653_11_gram465_run40 := by decide +kernel

private def box36653_11_gram465_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run40.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354))).map Grid.toRows)
private def box36653_11_gram465_run48 : Option (Grid 11) := box36653_11_gram465_run48Rows.map Grid.ofRows
private theorem box36653_11_gram465_run48_eq : (box36653_11_gram465_run40.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354)) = box36653_11_gram465_run48 := by decide +kernel

private def box36653_11_gram465_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run48.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a680))).map Grid.toRows)
private def box36653_11_gram465_run56 : Option (Grid 11) := box36653_11_gram465_run56Rows.map Grid.ofRows
private theorem box36653_11_gram465_run56_eq : (box36653_11_gram465_run48.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a680)) = box36653_11_gram465_run56 := by decide +kernel

private def box36653_11_gram465_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run56.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184))).map Grid.toRows)
private def box36653_11_gram465_run64 : Option (Grid 11) := box36653_11_gram465_run64Rows.map Grid.ofRows
private theorem box36653_11_gram465_run64_eq : (box36653_11_gram465_run56.bind (run row36653Orientation.signs 8 0x835185313160813063a881a531a5a68553a46184)) = box36653_11_gram465_run64 := by decide +kernel

private def box36653_11_gram465_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram465_run64.bind (run row36653Orientation.signs 2 0x83518531))).map Grid.toRows)
private def box36653_11_gram465_run72 : Option (Grid 11) := box36653_11_gram465_run72Rows.map Grid.ofRows
private theorem box36653_11_gram465_run72_eq : (box36653_11_gram465_run64.bind (run row36653Orientation.signs 2 0x83518531)) = box36653_11_gram465_run72 := by decide +kernel

private theorem box36653_11_gram465_run : box36653_11_gram464_left.bind (run row36653Orientation.signs 74 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a364605243808260326065206120641082a5a685a28540855062615260526580) = box36653_11_gram465_run72 :=
  run_from_eq row36653Orientation.signs 8 66 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a364605243808260326065206120641082a5a685a28540855062615260526580 box36653_11_gram465_run0_eq (run_from_eq row36653Orientation.signs 8 58 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a3646052438082603260652061206410 box36653_11_gram465_run8_eq (run_from_eq row36653Orientation.signs 8 50 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286 box36653_11_gram465_run16_eq (run_from_eq row36653Orientation.signs 8 42 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a3425360 box36653_11_gram465_run24_eq (run_from_eq row36653Orientation.signs 8 34 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a4 box36653_11_gram465_run32_eq (run_from_eq row36653Orientation.signs 8 26 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a6436052543182603260 box36653_11_gram465_run40_eq (run_from_eq row36653Orientation.signs 8 18 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354 box36653_11_gram465_run48_eq (run_from_eq row36653Orientation.signs 8 10 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a680 box36653_11_gram465_run56_eq (run_from_eq row36653Orientation.signs 8 2 0x835185313160813063a881a531a5a68553a46184 box36653_11_gram465_run64_eq (box36653_11_gram465_run72_eq)))))))))

def box36653_11_gram465 : Tree 11 := .close 74 0x835185313160813063a881a531a5a68553a46184a354a154a1838153805360525431a68031606520532032a8438553a46184a354a254a0638153a643605254318260326031606520532032a84286a685438553a46184a354a254a08381526052a342536082602150652064105410421053a84286a364605243808260326065206120641082a5a685a28540855062615260526580
private theorem box36653_11_gram465_checked : box36653_11_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram464_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram465_run (by decide +kernel)

private theorem box36653_11_gram466_run : box36653_11_gram464_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram464_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram464_right

private def box36653_11_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram464_right 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram466_left : Option (Grid 11) := box36653_11_gram466_leftRows.map Grid.ofRows
private theorem box36653_11_gram466_left_eq : splitChild? row36653Orientation.signs box36653_11_gram464_right 0 0 0 8 (174423483979417) false = box36653_11_gram466_left := by decide +kernel

private def box36653_11_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram464_right 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram466_right : Option (Grid 11) := box36653_11_gram466_rightRows.map Grid.ofRows
private theorem box36653_11_gram466_right_eq : splitChild? row36653Orientation.signs box36653_11_gram464_right 0 0 0 8 (174423483979417) true = box36653_11_gram466_right := by decide +kernel

private def box36653_11_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram466_left.bind (run row36653Orientation.signs 6 0xa083a3844380531040833180))).map Grid.toRows)
private def box36653_11_gram467_run0 : Option (Grid 11) := box36653_11_gram467_run0Rows.map Grid.ofRows
private theorem box36653_11_gram467_run0_eq : (box36653_11_gram466_left.bind (run row36653Orientation.signs 6 0xa083a3844380531040833180)) = box36653_11_gram467_run0 := by decide +kernel

private theorem box36653_11_gram467_run : box36653_11_gram466_left.bind (run row36653Orientation.signs 6 0xa083a3844380531040833180) = box36653_11_gram467_run0 :=
  box36653_11_gram467_run0_eq

private def box36653_11_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram467_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram467_left : Option (Grid 11) := box36653_11_gram467_leftRows.map Grid.ofRows
private theorem box36653_11_gram467_left_eq : splitChild? row36653Orientation.signs box36653_11_gram467_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram467_left := by decide +kernel

private def box36653_11_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram467_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram467_right : Option (Grid 11) := box36653_11_gram467_rightRows.map Grid.ofRows
private theorem box36653_11_gram467_right_eq : splitChild? row36653Orientation.signs box36653_11_gram467_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram467_right := by decide +kernel

private def box36653_11_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram467_left.bind (run row36653Orientation.signs 8 0x5062503232603250653032a8a2855063506260526530532053a832a8a3608210a086a685a285605265808150))).map Grid.toRows)
private def box36653_11_gram468_run0 : Option (Grid 11) := box36653_11_gram468_run0Rows.map Grid.ofRows
private theorem box36653_11_gram468_run0_eq : (box36653_11_gram467_left.bind (run row36653Orientation.signs 8 0x5062503232603250653032a8a2855063506260526530532053a832a8a3608210a086a685a285605265808150)) = box36653_11_gram468_run0 := by decide +kernel

private def box36653_11_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram468_run0.bind (run row36653Orientation.signs 8 0x5062503232603250653032a8a2855063506260526530532053a832a8))).map Grid.toRows)
private def box36653_11_gram468_run8 : Option (Grid 11) := box36653_11_gram468_run8Rows.map Grid.ofRows
private theorem box36653_11_gram468_run8_eq : (box36653_11_gram468_run0.bind (run row36653Orientation.signs 8 0x5062503232603250653032a8a2855063506260526530532053a832a8)) = box36653_11_gram468_run8 := by decide +kernel

private def box36653_11_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram468_run8.bind (run row36653Orientation.signs 6 0x5062503232603250653032a8))).map Grid.toRows)
private def box36653_11_gram468_run16 : Option (Grid 11) := box36653_11_gram468_run16Rows.map Grid.ofRows
private theorem box36653_11_gram468_run16_eq : (box36653_11_gram468_run8.bind (run row36653Orientation.signs 6 0x5062503232603250653032a8)) = box36653_11_gram468_run16 := by decide +kernel

private theorem box36653_11_gram468_run : box36653_11_gram467_left.bind (run row36653Orientation.signs 22 0x5062503232603250653032a8a2855063506260526530532053a832a8a3608210a086a685a285605265808150) = box36653_11_gram468_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5062503232603250653032a8a2855063506260526530532053a832a8a3608210a086a685a285605265808150 box36653_11_gram468_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x5062503232603250653032a8a2855063506260526530532053a832a8 box36653_11_gram468_run8_eq (box36653_11_gram468_run16_eq))

def box36653_11_gram468 : Tree 11 := .close 22 0x5062503232603250653032a8a2855063506260526530532053a832a8a3608210a086a685a285605265808150
private theorem box36653_11_gram468_checked : box36653_11_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram467_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram468_run (by decide +kernel)

private def box36653_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram467_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram469_run0 : Option (Grid 11) := box36653_11_gram469_run0Rows.map Grid.ofRows
private theorem box36653_11_gram469_run0_eq : (box36653_11_gram467_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram469_run0 := by decide +kernel

private theorem box36653_11_gram469_run : box36653_11_gram467_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram469_run0 :=
  box36653_11_gram469_run0_eq

private def box36653_11_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram469_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram469_left : Option (Grid 11) := box36653_11_gram469_leftRows.map Grid.ofRows
private theorem box36653_11_gram469_left_eq : splitChild? row36653Orientation.signs box36653_11_gram469_run0 0 0 0 5 (124518222493661) false = box36653_11_gram469_left := by decide +kernel

private def box36653_11_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram469_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram469_right : Option (Grid 11) := box36653_11_gram469_rightRows.map Grid.ofRows
private theorem box36653_11_gram469_right_eq : splitChild? row36653Orientation.signs box36653_11_gram469_run0 0 0 0 5 (124518222493661) true = box36653_11_gram469_right := by decide +kernel

private def box36653_11_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram469_left.bind (run row36653Orientation.signs 8 0x532053a8a35432515431315053a8a3424286a2855360821042106052658021505310))).map Grid.toRows)
private def box36653_11_gram470_run0 : Option (Grid 11) := box36653_11_gram470_run0Rows.map Grid.ofRows
private theorem box36653_11_gram470_run0_eq : (box36653_11_gram469_left.bind (run row36653Orientation.signs 8 0x532053a8a35432515431315053a8a3424286a2855360821042106052658021505310)) = box36653_11_gram470_run0 := by decide +kernel

private def box36653_11_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram470_run0.bind (run row36653Orientation.signs 8 0x532053a8a35432515431315053a8a3424286))).map Grid.toRows)
private def box36653_11_gram470_run8 : Option (Grid 11) := box36653_11_gram470_run8Rows.map Grid.ofRows
private theorem box36653_11_gram470_run8_eq : (box36653_11_gram470_run0.bind (run row36653Orientation.signs 8 0x532053a8a35432515431315053a8a3424286)) = box36653_11_gram470_run8 := by decide +kernel

private def box36653_11_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram470_run8.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_11_gram470_run16 : Option (Grid 11) := box36653_11_gram470_run16Rows.map Grid.ofRows
private theorem box36653_11_gram470_run16_eq : (box36653_11_gram470_run8.bind (run row36653Orientation.signs 1 0x5320)) = box36653_11_gram470_run16 := by decide +kernel

private theorem box36653_11_gram470_run : box36653_11_gram469_left.bind (run row36653Orientation.signs 17 0x532053a8a35432515431315053a8a3424286a2855360821042106052658021505310) = box36653_11_gram470_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x532053a8a35432515431315053a8a3424286a2855360821042106052658021505310 box36653_11_gram470_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x532053a8a35432515431315053a8a3424286 box36653_11_gram470_run8_eq (box36653_11_gram470_run16_eq))

def box36653_11_gram470 : Tree 11 := .close 17 0x532053a8a35432515431315053a8a3424286a2855360821042106052658021505310
private theorem box36653_11_gram470_checked : box36653_11_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram469_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram470_run (by decide +kernel)

private def box36653_11_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram469_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a354438053605410821040636052405165808150))).map Grid.toRows)
private def box36653_11_gram471_run0 : Option (Grid 11) := box36653_11_gram471_run0Rows.map Grid.ofRows
private theorem box36653_11_gram471_run0_eq : (box36653_11_gram469_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a285a354438053605410821040636052405165808150)) = box36653_11_gram471_run0 := by decide +kernel

private def box36653_11_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram471_run0.bind (run row36653Orientation.signs 7 0x5032325053a832a8a285a3544380))).map Grid.toRows)
private def box36653_11_gram471_run8 : Option (Grid 11) := box36653_11_gram471_run8Rows.map Grid.ofRows
private theorem box36653_11_gram471_run8_eq : (box36653_11_gram471_run0.bind (run row36653Orientation.signs 7 0x5032325053a832a8a285a3544380)) = box36653_11_gram471_run8 := by decide +kernel

private theorem box36653_11_gram471_run : box36653_11_gram469_right.bind (run row36653Orientation.signs 15 0x5032325053a832a8a285a354438053605410821040636052405165808150) = box36653_11_gram471_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5032325053a832a8a285a354438053605410821040636052405165808150 box36653_11_gram471_run0_eq (box36653_11_gram471_run8_eq)

def box36653_11_gram471 : Tree 11 := .close 15 0x5032325053a832a8a285a354438053605410821040636052405165808150
private theorem box36653_11_gram471_checked : box36653_11_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram469_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram471_run (by decide +kernel)

def box36653_11_gram469 : Tree 11 := .split 1 0x53a8 0 5 (124518222493661) box36653_11_gram470 box36653_11_gram471
private theorem box36653_11_gram469_checked : box36653_11_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram467_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram469_run box36653_11_gram469_left_eq box36653_11_gram469_right_eq box36653_11_gram470_checked box36653_11_gram471_checked

def box36653_11_gram467 : Tree 11 := .split 6 0xa083a3844380531040833180 5 8 (-124518222493662) box36653_11_gram468 box36653_11_gram469
private theorem box36653_11_gram467_checked : box36653_11_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram466_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram467_run box36653_11_gram467_left_eq box36653_11_gram467_right_eq box36653_11_gram468_checked box36653_11_gram469_checked

private def box36653_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram466_right.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a28540855362815261526052658081308210))).map Grid.toRows)
private def box36653_11_gram472_run0 : Option (Grid 11) := box36653_11_gram472_run0Rows.map Grid.ofRows
private theorem box36653_11_gram472_run0_eq : (box36653_11_gram466_right.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a28540855362815261526052658081308210)) = box36653_11_gram472_run0 := by decide +kernel

private def box36653_11_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram472_run0.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a285))).map Grid.toRows)
private def box36653_11_gram472_run8 : Option (Grid 11) := box36653_11_gram472_run8Rows.map Grid.ofRows
private theorem box36653_11_gram472_run8_eq : (box36653_11_gram472_run0.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a285)) = box36653_11_gram472_run8 := by decide +kernel

private def box36653_11_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram472_run8.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184))).map Grid.toRows)
private def box36653_11_gram472_run16 : Option (Grid 11) := box36653_11_gram472_run16Rows.map Grid.ofRows
private theorem box36653_11_gram472_run16_eq : (box36653_11_gram472_run8.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184)) = box36653_11_gram472_run16 := by decide +kernel

private def box36653_11_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram472_run16.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453))).map Grid.toRows)
private def box36653_11_gram472_run24 : Option (Grid 11) := box36653_11_gram472_run24Rows.map Grid.ofRows
private theorem box36653_11_gram472_run24_eq : (box36653_11_gram472_run16.bind (run row36653Orientation.signs 8 0x20535062503265313160532053a832a8a2856184a3546453)) = box36653_11_gram472_run24 := by decide +kernel

private def box36653_11_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram472_run24.bind (run row36653Orientation.signs 4 0x2053506250326531))).map Grid.toRows)
private def box36653_11_gram472_run32 : Option (Grid 11) := box36653_11_gram472_run32Rows.map Grid.ofRows
private theorem box36653_11_gram472_run32_eq : (box36653_11_gram472_run24.bind (run row36653Orientation.signs 4 0x2053506250326531)) = box36653_11_gram472_run32 := by decide +kernel

private theorem box36653_11_gram472_run : box36653_11_gram466_right.bind (run row36653Orientation.signs 36 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a28540855362815261526052658081308210) = box36653_11_gram472_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a28540855362815261526052658081308210 box36653_11_gram472_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a285 box36653_11_gram472_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184 box36653_11_gram472_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x20535062503265313160532053a832a8a2856184a3546453 box36653_11_gram472_run24_eq (box36653_11_gram472_run32_eq))))

def box36653_11_gram472 : Tree 11 := .close 36 0x20535062503265313160532053a832a8a2856184a35464538153615354313160823053a832a86184a342643143803180821042104286a28540855362815261526052658081308210
private theorem box36653_11_gram472_checked : box36653_11_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram466_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram472_run (by decide +kernel)

def box36653_11_gram466 : Tree 11 := .split 0 0x0 0 8 (174423483979417) box36653_11_gram467 box36653_11_gram472
private theorem box36653_11_gram466_checked : box36653_11_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram464_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram466_run box36653_11_gram466_left_eq box36653_11_gram466_right_eq box36653_11_gram467_checked box36653_11_gram472_checked

def box36653_11_gram464 : Tree 11 := .split 3 0x815281308210 5 8 (-149470853236540) box36653_11_gram465 box36653_11_gram466
private theorem box36653_11_gram464_checked : box36653_11_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram420_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram464_run box36653_11_gram464_left_eq box36653_11_gram464_right_eq box36653_11_gram465_checked box36653_11_gram466_checked

def box36653_11_gram420 : Tree 11 := .split 1 0x2150 0 8 (149470853236539) box36653_11_gram421 box36653_11_gram464
theorem box36653_11_gram420_checked : box36653_11_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram419_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram420_run box36653_11_gram420_left_eq box36653_11_gram420_right_eq box36653_11_gram421_checked box36653_11_gram464_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
