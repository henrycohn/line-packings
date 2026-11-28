module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram714_run : box17503_14_gram713_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram713_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram713_left

private def box17503_14_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram713_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram714_left : Option (Grid 11) := box17503_14_gram714_leftRows.map Grid.ofRows
private theorem box17503_14_gram714_left_eq : splitChild? row17503Orientation.signs box17503_14_gram713_left 0 0 1 8 (176708850399454) false = box17503_14_gram714_left := by decide +kernel

private def box17503_14_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram713_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram714_right : Option (Grid 11) := box17503_14_gram714_rightRows.map Grid.ofRows
private theorem box17503_14_gram714_right_eq : splitChild? row17503Orientation.signs box17503_14_gram713_left 0 0 1 8 (176708850399454) true = box17503_14_gram714_right := by decide +kernel

private def box17503_14_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram714_left.bind (run row17503Orientation.signs 7 0x5183a08153a887a3a083a3818031))).map Grid.toRows)
private def box17503_14_gram715_run0 : Option (Grid 11) := box17503_14_gram715_run0Rows.map Grid.ofRows
private theorem box17503_14_gram715_run0_eq : (box17503_14_gram714_left.bind (run row17503Orientation.signs 7 0x5183a08153a887a3a083a3818031)) = box17503_14_gram715_run0 := by decide +kernel

private theorem box17503_14_gram715_run : box17503_14_gram714_left.bind (run row17503Orientation.signs 7 0x5183a08153a887a3a083a3818031) = box17503_14_gram715_run0 :=
  box17503_14_gram715_run0_eq

private def box17503_14_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram715_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram715_left : Option (Grid 11) := box17503_14_gram715_leftRows.map Grid.ofRows
private theorem box17503_14_gram715_left_eq : splitChild? row17503Orientation.signs box17503_14_gram715_run0 0 0 1 10 (89710961707705) false = box17503_14_gram715_left := by decide +kernel

private def box17503_14_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram715_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram715_right : Option (Grid 11) := box17503_14_gram715_rightRows.map Grid.ofRows
private theorem box17503_14_gram715_right_eq : splitChild? row17503Orientation.signs box17503_14_gram715_run0 0 0 1 10 (89710961707705) true = box17503_14_gram715_right := by decide +kernel

private def box17503_14_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram715_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a851a8a187918491837083817387a184a1))).map Grid.toRows)
private def box17503_14_gram716_run0 : Option (Grid 11) := box17503_14_gram716_run0Rows.map Grid.ofRows
private theorem box17503_14_gram716_run0_eq : (box17503_14_gram715_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a851a8a187918491837083817387a184a1)) = box17503_14_gram716_run0 := by decide +kernel

private def box17503_14_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram716_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a8))).map Grid.toRows)
private def box17503_14_gram716_run8 : Option (Grid 11) := box17503_14_gram716_run8Rows.map Grid.ofRows
private theorem box17503_14_gram716_run8_eq : (box17503_14_gram716_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a8)) = box17503_14_gram716_run8 := by decide +kernel

private def box17503_14_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram716_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_14_gram716_run16 : Option (Grid 11) := box17503_14_gram716_run16Rows.map Grid.ofRows
private theorem box17503_14_gram716_run16_eq : (box17503_14_gram716_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a1)) = box17503_14_gram716_run16 := by decide +kernel

private theorem box17503_14_gram716_run : box17503_14_gram715_left.bind (run row17503Orientation.signs 24 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a851a8a187918491837083817387a184a1) = box17503_14_gram716_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a851a8a187918491837083817387a184a1 box17503_14_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a8 box17503_14_gram716_run8_eq (box17503_14_gram716_run16_eq))

def box17503_14_gram716 : Tree 11 := .close 24 0x312021a99276a28572859184a97475a184a174a197817481a8718270723071a851a8a187918491837083817387a184a1
private theorem box17503_14_gram716_checked : box17503_14_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram715_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram716_run (by decide +kernel)

private def box17503_14_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram715_right.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a1904175a8918487a384a140a1a381a371a041))).map Grid.toRows)
private def box17503_14_gram717_run0 : Option (Grid 11) := box17503_14_gram717_run0Rows.map Grid.ofRows
private theorem box17503_14_gram717_run0_eq : (box17503_14_gram715_right.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a1904175a8918487a384a140a1a381a371a041)) = box17503_14_gram717_run0 := by decide +kernel

private def box17503_14_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram717_run0.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a19041))).map Grid.toRows)
private def box17503_14_gram717_run8 : Option (Grid 11) := box17503_14_gram717_run8Rows.map Grid.ofRows
private theorem box17503_14_gram717_run8_eq : (box17503_14_gram717_run0.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a19041)) = box17503_14_gram717_run8 := by decide +kernel

private def box17503_14_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram717_run8.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187918375a140a1938151a8a0879183))).map Grid.toRows)
private def box17503_14_gram717_run16 : Option (Grid 11) := box17503_14_gram717_run16Rows.map Grid.ofRows
private theorem box17503_14_gram717_run16_eq : (box17503_14_gram717_run8.bind (run row17503Orientation.signs 8 0xa251518775a1518775a15187918375a140a1938151a8a0879183)) = box17503_14_gram717_run16 := by decide +kernel

private def box17503_14_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram717_run16.bind (run row17503Orientation.signs 5 0xa251518775a1518775a1))).map Grid.toRows)
private def box17503_14_gram717_run24 : Option (Grid 11) := box17503_14_gram717_run24Rows.map Grid.ofRows
private theorem box17503_14_gram717_run24_eq : (box17503_14_gram717_run16.bind (run row17503Orientation.signs 5 0xa251518775a1518775a1)) = box17503_14_gram717_run24 := by decide +kernel

private theorem box17503_14_gram717_run : box17503_14_gram715_right.bind (run row17503Orientation.signs 29 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a1904175a8918487a384a140a1a381a371a041) = box17503_14_gram717_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a1904175a8918487a384a140a1a381a371a041 box17503_14_gram717_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a19041 box17503_14_gram717_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa251518775a1518775a15187918375a140a1938151a8a0879183 box17503_14_gram717_run16_eq (box17503_14_gram717_run24_eq)))

private def box17503_14_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram717_run24 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram717_left : Option (Grid 11) := box17503_14_gram717_leftRows.map Grid.ofRows
private theorem box17503_14_gram717_left_eq : splitChild? row17503Orientation.signs box17503_14_gram717_run24 0 0 8 10 (-40397740279893) false = box17503_14_gram717_left := by decide +kernel

private def box17503_14_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram717_run24 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram717_right : Option (Grid 11) := box17503_14_gram717_rightRows.map Grid.ofRows
private theorem box17503_14_gram717_right_eq : splitChild? row17503Orientation.signs box17503_14_gram717_run24 0 0 8 10 (-40397740279893) true = box17503_14_gram717_right := by decide +kernel

private def box17503_14_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram717_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a197819381703182a071a851a8a2859184908484a082a0))).map Grid.toRows)
private def box17503_14_gram718_run0 : Option (Grid 11) := box17503_14_gram718_run0Rows.map Grid.ofRows
private theorem box17503_14_gram718_run0_eq : (box17503_14_gram717_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a197819381703182a071a851a8a2859184908484a082a0)) = box17503_14_gram718_run0 := by decide +kernel

private def box17503_14_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram718_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a1978193817031))).map Grid.toRows)
private def box17503_14_gram718_run8 : Option (Grid 11) := box17503_14_gram718_run8Rows.map Grid.ofRows
private theorem box17503_14_gram718_run8_eq : (box17503_14_gram718_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a1978193817031)) = box17503_14_gram718_run8 := by decide +kernel

private def box17503_14_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram718_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a0958021a950a8a0879276a285))).map Grid.toRows)
private def box17503_14_gram718_run16 : Option (Grid 11) := box17503_14_gram718_run16Rows.map Grid.ofRows
private theorem box17503_14_gram718_run16_eq : (box17503_14_gram718_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a0958021a950a8a0879276a285)) = box17503_14_gram718_run16 := by decide +kernel

private def box17503_14_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram718_run16.bind (run row17503Orientation.signs 4 0x905295a192a1a251))).map Grid.toRows)
private def box17503_14_gram718_run24 : Option (Grid 11) := box17503_14_gram718_run24Rows.map Grid.ofRows
private theorem box17503_14_gram718_run24_eq : (box17503_14_gram718_run16.bind (run row17503Orientation.signs 4 0x905295a192a1a251)) = box17503_14_gram718_run24 := by decide +kernel

private theorem box17503_14_gram718_run : box17503_14_gram717_left.bind (run row17503Orientation.signs 28 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a197819381703182a071a851a8a2859184908484a082a0) = box17503_14_gram718_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a197819381703182a071a851a8a2859184908484a082a0 box17503_14_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a1978193817031 box17503_14_gram718_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a192a1a251a92121a0958021a950a8a0879276a285 box17503_14_gram718_run16_eq (box17503_14_gram718_run24_eq)))

def box17503_14_gram718 : Tree 11 := .close 28 0x905295a192a1a251a92121a0958021a950a8a0879276a2857285a974918375a174a197819381703182a071a851a8a2859184908484a082a0
private theorem box17503_14_gram718_checked : box17503_14_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram718_run (by decide +kernel)

private def box17503_14_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram717_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a28591847183708387a184a140a1a08182a0))).map Grid.toRows)
private def box17503_14_gram719_run0 : Option (Grid 11) := box17503_14_gram719_run0Rows.map Grid.ofRows
private theorem box17503_14_gram719_run0_eq : (box17503_14_gram717_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a28591847183708387a184a140a1a08182a0)) = box17503_14_gram719_run0 := by decide +kernel

private def box17503_14_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram719_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a285))).map Grid.toRows)
private def box17503_14_gram719_run8 : Option (Grid 11) := box17503_14_gram719_run8Rows.map Grid.ofRows
private theorem box17503_14_gram719_run8_eq : (box17503_14_gram719_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a285)) = box17503_14_gram719_run8 := by decide +kernel

private def box17503_14_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram719_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974918375a174a197819381))).map Grid.toRows)
private def box17503_14_gram719_run16 : Option (Grid 11) := box17503_14_gram719_run16Rows.map Grid.ofRows
private theorem box17503_14_gram719_run16_eq : (box17503_14_gram719_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974918375a174a197819381)) = box17503_14_gram719_run16 := by decide +kernel

private def box17503_14_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram719_run16.bind (run row17503Orientation.signs 6 0x93212130321021a99276a285))).map Grid.toRows)
private def box17503_14_gram719_run24 : Option (Grid 11) := box17503_14_gram719_run24Rows.map Grid.ofRows
private theorem box17503_14_gram719_run24_eq : (box17503_14_gram719_run16.bind (run row17503Orientation.signs 6 0x93212130321021a99276a285)) = box17503_14_gram719_run24 := by decide +kernel

private theorem box17503_14_gram719_run : box17503_14_gram717_right.bind (run row17503Orientation.signs 30 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a28591847183708387a184a140a1a08182a0) = box17503_14_gram719_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a28591847183708387a184a140a1a08182a0 box17503_14_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a285 box17503_14_gram719_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321021a99276a28572859184a974918375a174a197819381 box17503_14_gram719_run16_eq (box17503_14_gram719_run24_eq)))

def box17503_14_gram719 : Tree 11 := .close 30 0x93212130321021a99276a28572859184a974918375a174a19781938184a082a021a071a881a75187a087a28591847183708387a184a140a1a08182a0
private theorem box17503_14_gram719_checked : box17503_14_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram717_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram719_run (by decide +kernel)

def box17503_14_gram717 : Tree 11 := .split 29 0xa251518775a1518775a15187918375a140a1938151a8a08791835183748153a871a8a387708387a1904175a8918487a384a140a1a381a371a041 8 10 (-40397740279893) box17503_14_gram718 box17503_14_gram719
private theorem box17503_14_gram717_checked : box17503_14_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram715_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram717_run box17503_14_gram717_left_eq box17503_14_gram717_right_eq box17503_14_gram718_checked box17503_14_gram719_checked

def box17503_14_gram715 : Tree 11 := .split 7 0x5183a08153a887a3a083a3818031 1 10 (89710961707705) box17503_14_gram716 box17503_14_gram717
private theorem box17503_14_gram715_checked : box17503_14_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram714_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram715_run box17503_14_gram715_left_eq box17503_14_gram715_right_eq box17503_14_gram716_checked box17503_14_gram717_checked

private def box17503_14_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram714_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_14_gram720_run0 : Option (Grid 11) := box17503_14_gram720_run0Rows.map Grid.ofRows
private theorem box17503_14_gram720_run0_eq : (box17503_14_gram714_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram720_run0 := by decide +kernel

private theorem box17503_14_gram720_run : box17503_14_gram714_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram720_run0 :=
  box17503_14_gram720_run0_eq

private def box17503_14_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram720_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram720_left : Option (Grid 11) := box17503_14_gram720_leftRows.map Grid.ofRows
private theorem box17503_14_gram720_left_eq : splitChild? row17503Orientation.signs box17503_14_gram720_run0 0 0 1 10 (89710961707705) false = box17503_14_gram720_left := by decide +kernel

private def box17503_14_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram720_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram720_right : Option (Grid 11) := box17503_14_gram720_rightRows.map Grid.ofRows
private theorem box17503_14_gram720_right_eq : splitChild? row17503Orientation.signs box17503_14_gram720_run0 0 0 1 10 (89710961707705) true = box17503_14_gram720_right := by decide +kernel

private def box17503_14_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram720_left.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_14_gram721_run0 : Option (Grid 11) := box17503_14_gram721_run0Rows.map Grid.ofRows
private theorem box17503_14_gram721_run0_eq : (box17503_14_gram720_left.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_14_gram721_run0 := by decide +kernel

private theorem box17503_14_gram721_run : box17503_14_gram720_left.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_14_gram721_run0 :=
  box17503_14_gram721_run0_eq

private def box17503_14_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram721_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram721_left : Option (Grid 11) := box17503_14_gram721_leftRows.map Grid.ofRows
private theorem box17503_14_gram721_left_eq : splitChild? row17503Orientation.signs box17503_14_gram721_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram721_left := by decide +kernel

private def box17503_14_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram721_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram721_right : Option (Grid 11) := box17503_14_gram721_rightRows.map Grid.ofRows
private theorem box17503_14_gram721_right_eq : splitChild? row17503Orientation.signs box17503_14_gram721_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram721_right := by decide +kernel

private def box17503_14_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram721_left.bind (run row17503Orientation.signs 8 0x7451904154a851a8a08791849183708387a184a1))).map Grid.toRows)
private def box17503_14_gram722_run0 : Option (Grid 11) := box17503_14_gram722_run0Rows.map Grid.ofRows
private theorem box17503_14_gram722_run0_eq : (box17503_14_gram721_left.bind (run row17503Orientation.signs 8 0x7451904154a851a8a08791849183708387a184a1)) = box17503_14_gram722_run0 := by decide +kernel

private def box17503_14_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram722_run0.bind (run row17503Orientation.signs 2 0x74519041))).map Grid.toRows)
private def box17503_14_gram722_run8 : Option (Grid 11) := box17503_14_gram722_run8Rows.map Grid.ofRows
private theorem box17503_14_gram722_run8_eq : (box17503_14_gram722_run0.bind (run row17503Orientation.signs 2 0x74519041)) = box17503_14_gram722_run8 := by decide +kernel

private theorem box17503_14_gram722_run : box17503_14_gram721_left.bind (run row17503Orientation.signs 10 0x7451904154a851a8a08791849183708387a184a1) = box17503_14_gram722_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7451904154a851a8a08791849183708387a184a1 box17503_14_gram722_run0_eq (box17503_14_gram722_run8_eq)

private def box17503_14_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram722_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram722_left : Option (Grid 11) := box17503_14_gram722_leftRows.map Grid.ofRows
private theorem box17503_14_gram722_left_eq : splitChild? row17503Orientation.signs box17503_14_gram722_run8 0 0 1 8 (188687280159868) false = box17503_14_gram722_left := by decide +kernel

private def box17503_14_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram722_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram722_right : Option (Grid 11) := box17503_14_gram722_rightRows.map Grid.ofRows
private theorem box17503_14_gram722_right_eq : splitChild? row17503Orientation.signs box17503_14_gram722_run8 0 0 1 8 (188687280159868) true = box17503_14_gram722_right := by decide +kernel

private def box17503_14_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram722_left.bind (run row17503Orientation.signs 8 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a19381a08140818031))).map Grid.toRows)
private def box17503_14_gram723_run0 : Option (Grid 11) := box17503_14_gram723_run0Rows.map Grid.ofRows
private theorem box17503_14_gram723_run0_eq : (box17503_14_gram722_left.bind (run row17503Orientation.signs 8 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a19381a08140818031)) = box17503_14_gram723_run0 := by decide +kernel

private def box17503_14_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram723_run0.bind (run row17503Orientation.signs 8 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a0879184))).map Grid.toRows)
private def box17503_14_gram723_run8 : Option (Grid 11) := box17503_14_gram723_run8Rows.map Grid.ofRows
private theorem box17503_14_gram723_run8_eq : (box17503_14_gram723_run0.bind (run row17503Orientation.signs 8 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a0879184)) = box17503_14_gram723_run8 := by decide +kernel

private def box17503_14_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram723_run8.bind (run row17503Orientation.signs 8 0x512021a992769184a97474a19781a2517251))).map Grid.toRows)
private def box17503_14_gram723_run16 : Option (Grid 11) := box17503_14_gram723_run16Rows.map Grid.ofRows
private theorem box17503_14_gram723_run16_eq : (box17503_14_gram723_run8.bind (run row17503Orientation.signs 8 0x512021a992769184a97474a19781a2517251)) = box17503_14_gram723_run16 := by decide +kernel

private def box17503_14_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram723_run16.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_14_gram723_run24 : Option (Grid 11) := box17503_14_gram723_run24Rows.map Grid.ofRows
private theorem box17503_14_gram723_run24_eq : (box17503_14_gram723_run16.bind (run row17503Orientation.signs 1 0x5120)) = box17503_14_gram723_run24 := by decide +kernel

private theorem box17503_14_gram723_run : box17503_14_gram722_left.bind (run row17503Orientation.signs 25 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a19381a08140818031) = box17503_14_gram723_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a19381a08140818031 box17503_14_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a0879184 box17503_14_gram723_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a992769184a97474a19781a2517251 box17503_14_gram723_run16_eq (box17503_14_gram723_run24_eq)))

def box17503_14_gram723 : Tree 11 := .close 25 0x512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a19381a08140818031
private theorem box17503_14_gram723_checked : box17503_14_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram722_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram723_run (by decide +kernel)

private def box17503_14_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram722_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a850a89384918484a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram724_run0 : Option (Grid 11) := box17503_14_gram724_run0Rows.map Grid.ofRows
private theorem box17503_14_gram724_run0_eq : (box17503_14_gram722_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a850a89384918484a140a14381a0818031)) = box17503_14_gram724_run0 := by decide +kernel

private def box17503_14_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram724_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a8))).map Grid.toRows)
private def box17503_14_gram724_run8 : Option (Grid 11) := box17503_14_gram724_run8Rows.map Grid.ofRows
private theorem box17503_14_gram724_run8_eq : (box17503_14_gram724_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a8)) = box17503_14_gram724_run8 := by decide +kernel

private def box17503_14_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram724_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a1))).map Grid.toRows)
private def box17503_14_gram724_run16 : Option (Grid 11) := box17503_14_gram724_run16Rows.map Grid.ofRows
private theorem box17503_14_gram724_run16_eq : (box17503_14_gram724_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a1)) = box17503_14_gram724_run16 := by decide +kernel

private def box17503_14_gram724_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram724_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0))).map Grid.toRows)
private def box17503_14_gram724_run24 : Option (Grid 11) := box17503_14_gram724_run24Rows.map Grid.ofRows
private theorem box17503_14_gram724_run24_eq : (box17503_14_gram724_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0)) = box17503_14_gram724_run24 := by decide +kernel

private def box17503_14_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram724_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a285728591839543))).map Grid.toRows)
private def box17503_14_gram724_run32 : Option (Grid 11) := box17503_14_gram724_run32Rows.map Grid.ofRows
private theorem box17503_14_gram724_run32_eq : (box17503_14_gram724_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a285728591839543)) = box17503_14_gram724_run32 := by decide +kernel

private def box17503_14_gram724_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram724_run32.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a921))).map Grid.toRows)
private def box17503_14_gram724_run40 : Option (Grid 11) := box17503_14_gram724_run40Rows.map Grid.ofRows
private theorem box17503_14_gram724_run40_eq : (box17503_14_gram724_run32.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905297a192a1a921)) = box17503_14_gram724_run40 := by decide +kernel

private def box17503_14_gram724_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram724_run40.bind (run row17503Orientation.signs 3 0x5420421021a9))).map Grid.toRows)
private def box17503_14_gram724_run48 : Option (Grid 11) := box17503_14_gram724_run48Rows.map Grid.ofRows
private theorem box17503_14_gram724_run48_eq : (box17503_14_gram724_run40.bind (run row17503Orientation.signs 3 0x5420421021a9)) = box17503_14_gram724_run48 := by decide +kernel

private theorem box17503_14_gram724_run : box17503_14_gram722_right.bind (run row17503Orientation.signs 51 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a850a89384918484a140a14381a0818031) = box17503_14_gram724_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a850a89384918484a140a14381a0818031 box17503_14_gram724_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a8 box17503_14_gram724_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a1 box17503_14_gram724_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0 box17503_14_gram724_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a285728591839543 box17503_14_gram724_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x5420421021a940989276a2857285905297a192a1a921 box17503_14_gram724_run40_eq (box17503_14_gram724_run48_eq))))))

def box17503_14_gram724 : Tree 11 := .close 51 0x5420421021a940989276a2857285905297a192a1a92182a042a021a09276a28572859183954397a19381a94182a0a2859183938182a0a2859183938182a053a8a087918375a154a14381a371a251215071a851a870a850a89384918484a140a14381a0818031
private theorem box17503_14_gram724_checked : box17503_14_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram722_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram724_run (by decide +kernel)

def box17503_14_gram722 : Tree 11 := .split 10 0x7451904154a851a8a08791849183708387a184a1 1 8 (188687280159868) box17503_14_gram723 box17503_14_gram724
private theorem box17503_14_gram722_checked : box17503_14_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram721_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram722_run box17503_14_gram722_left_eq box17503_14_gram722_right_eq box17503_14_gram723_checked box17503_14_gram724_checked

private def box17503_14_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram721_right.bind (run row17503Orientation.signs 8 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a08791835183708387a195a853a8918487a384a1))).map Grid.toRows)
private def box17503_14_gram725_run0 : Option (Grid 11) := box17503_14_gram725_run0Rows.map Grid.ofRows
private theorem box17503_14_gram725_run0_eq : (box17503_14_gram721_right.bind (run row17503Orientation.signs 8 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a08791835183708387a195a853a8918487a384a1)) = box17503_14_gram725_run0 := by decide +kernel

private def box17503_14_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram725_run0.bind (run row17503Orientation.signs 8 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a0879183))).map Grid.toRows)
private def box17503_14_gram725_run8 : Option (Grid 11) := box17503_14_gram725_run8Rows.map Grid.ofRows
private theorem box17503_14_gram725_run8_eq : (box17503_14_gram725_run0.bind (run row17503Orientation.signs 8 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a0879183)) = box17503_14_gram725_run8 := by decide +kernel

private def box17503_14_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram725_run8.bind (run row17503Orientation.signs 8 0x91839381918393819183918493819041723084a79184918375a174a140a193817031))).map Grid.toRows)
private def box17503_14_gram725_run16 : Option (Grid 11) := box17503_14_gram725_run16Rows.map Grid.ofRows
private theorem box17503_14_gram725_run16_eq : (box17503_14_gram725_run8.bind (run row17503Orientation.signs 8 0x91839381918393819183918493819041723084a79184918375a174a140a193817031)) = box17503_14_gram725_run16 := by decide +kernel

private def box17503_14_gram725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram725_run16.bind (run row17503Orientation.signs 8 0x918393819183938191839184938190417230))).map Grid.toRows)
private def box17503_14_gram725_run24 : Option (Grid 11) := box17503_14_gram725_run24Rows.map Grid.ofRows
private theorem box17503_14_gram725_run24_eq : (box17503_14_gram725_run16.bind (run row17503Orientation.signs 8 0x918393819183938191839184938190417230)) = box17503_14_gram725_run24 := by decide +kernel

private def box17503_14_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram725_run24.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram725_run32 : Option (Grid 11) := box17503_14_gram725_run32Rows.map Grid.ofRows
private theorem box17503_14_gram725_run32_eq : (box17503_14_gram725_run24.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram725_run32 := by decide +kernel

private theorem box17503_14_gram725_run : box17503_14_gram721_right.bind (run row17503Orientation.signs 33 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a08791835183708387a195a853a8918487a384a1) = box17503_14_gram725_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a08791835183708387a195a853a8918487a384a1 box17503_14_gram725_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a0879183 box17503_14_gram725_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x91839381918393819183918493819041723084a79184918375a174a140a193817031 box17503_14_gram725_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x918393819183938191839184938190417230 box17503_14_gram725_run24_eq (box17503_14_gram725_run32_eq))))

private def box17503_14_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram725_run32 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram725_left : Option (Grid 11) := box17503_14_gram725_leftRows.map Grid.ofRows
private theorem box17503_14_gram725_left_eq : splitChild? row17503Orientation.signs box17503_14_gram725_run32 0 0 1 8 (188687280159868) false = box17503_14_gram725_left := by decide +kernel

private def box17503_14_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram725_run32 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram725_right : Option (Grid 11) := box17503_14_gram725_rightRows.map Grid.ofRows
private theorem box17503_14_gram725_right_eq : splitChild? row17503Orientation.signs box17503_14_gram725_run32 0 0 1 8 (188687280159868) true = box17503_14_gram725_right := by decide +kernel

private def box17503_14_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram725_left.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a0879276728591849183708387a184a197819381a0818031))).map Grid.toRows)
private def box17503_14_gram726_run0 : Option (Grid 11) := box17503_14_gram726_run0Rows.map Grid.ofRows
private theorem box17503_14_gram726_run0_eq : (box17503_14_gram725_left.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a0879276728591849183708387a184a197819381a0818031)) = box17503_14_gram726_run0 := by decide +kernel

private def box17503_14_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram726_run0.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a087927672859184))).map Grid.toRows)
private def box17503_14_gram726_run8 : Option (Grid 11) := box17503_14_gram726_run8Rows.map Grid.ofRows
private theorem box17503_14_gram726_run8_eq : (box17503_14_gram726_run0.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a087927672859184)) = box17503_14_gram726_run8 := by decide +kernel

private def box17503_14_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram726_run8.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a8))).map Grid.toRows)
private def box17503_14_gram726_run16 : Option (Grid 11) := box17503_14_gram726_run16Rows.map Grid.ofRows
private theorem box17503_14_gram726_run16_eq : (box17503_14_gram726_run8.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a8)) = box17503_14_gram726_run16 := by decide +kernel

private def box17503_14_gram726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram726_run16.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a0))).map Grid.toRows)
private def box17503_14_gram726_run24 : Option (Grid 11) := box17503_14_gram726_run24Rows.map Grid.ofRows
private theorem box17503_14_gram726_run24_eq : (box17503_14_gram726_run16.bind (run row17503Orientation.signs 8 0x92767285976275a197817251923182a032a0)) = box17503_14_gram726_run24 := by decide +kernel

private def box17503_14_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram726_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_14_gram726_run32 : Option (Grid 11) := box17503_14_gram726_run32Rows.map Grid.ofRows
private theorem box17503_14_gram726_run32_eq : (box17503_14_gram726_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_14_gram726_run32 := by decide +kernel

private theorem box17503_14_gram726_run : box17503_14_gram725_left.bind (run row17503Orientation.signs 33 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a0879276728591849183708387a184a197819381a0818031) = box17503_14_gram726_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a0879276728591849183708387a184a197819381a0818031 box17503_14_gram726_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a087927672859184 box17503_14_gram726_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a8 box17503_14_gram726_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x92767285976275a197817251923182a032a0 box17503_14_gram726_run24_eq (box17503_14_gram726_run32_eq))))

def box17503_14_gram726 : Tree 11 := .close 33 0x92767285976275a197817251923182a032a021a03270a2502150723075a871a851a850a8a387a1875187a0879276728591849183708387a184a197819381a0818031
private theorem box17503_14_gram726_checked : box17503_14_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram725_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram726_run (by decide +kernel)

private def box17503_14_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram725_right.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a843989184918384a140a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram727_run0 : Option (Grid 11) := box17503_14_gram727_run0Rows.map Grid.ofRows
private theorem box17503_14_gram727_run0_eq : (box17503_14_gram725_right.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a843989184918384a140a193814381a0818031)) = box17503_14_gram727_run0 := by decide +kernel

private def box17503_14_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram727_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a84398))).map Grid.toRows)
private def box17503_14_gram727_run8 : Option (Grid 11) := box17503_14_gram727_run8Rows.map Grid.ofRows
private theorem box17503_14_gram727_run8_eq : (box17503_14_gram727_run0.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a84398)) = box17503_14_gram727_run8 := by decide +kernel

private def box17503_14_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram727_run8.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a08772859183))).map Grid.toRows)
private def box17503_14_gram727_run16 : Option (Grid 11) := box17503_14_gram727_run16Rows.map Grid.ofRows
private theorem box17503_14_gram727_run16_eq : (box17503_14_gram727_run8.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a08772859183)) = box17503_14_gram727_run16 := by decide +kernel

private def box17503_14_gram727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram727_run16.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a9413270))).map Grid.toRows)
private def box17503_14_gram727_run24 : Option (Grid 11) := box17503_14_gram727_run24Rows.map Grid.ofRows
private theorem box17503_14_gram727_run24_eq : (box17503_14_gram727_run16.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a9413270)) = box17503_14_gram727_run24 := by decide +kernel

private def box17503_14_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram727_run24.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a8429692769183))).map Grid.toRows)
private def box17503_14_gram727_run32 : Option (Grid 11) := box17503_14_gram727_run32Rows.map Grid.ofRows
private theorem box17503_14_gram727_run32_eq : (box17503_14_gram727_run24.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a8429692769183)) = box17503_14_gram727_run32 := by decide +kernel

private def box17503_14_gram727_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram727_run32.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a8927691839543))).map Grid.toRows)
private def box17503_14_gram727_run40 : Option (Grid 11) := box17503_14_gram727_run40Rows.map Grid.ofRows
private theorem box17503_14_gram727_run40_eq : (box17503_14_gram727_run32.bind (run row17503Orientation.signs 8 0xa8418490905292a1a251a941a2909580213090a8927691839543)) = box17503_14_gram727_run40 := by decide +kernel

private def box17503_14_gram727_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram727_run40.bind (run row17503Orientation.signs 5 0xa8418490905292a1a251))).map Grid.toRows)
private def box17503_14_gram727_run48 : Option (Grid 11) := box17503_14_gram727_run48Rows.map Grid.ofRows
private theorem box17503_14_gram727_run48_eq : (box17503_14_gram727_run40.bind (run row17503Orientation.signs 5 0xa8418490905292a1a251)) = box17503_14_gram727_run48 := by decide +kernel

private theorem box17503_14_gram727_run : box17503_14_gram725_right.bind (run row17503Orientation.signs 53 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a843989184918384a140a193814381a0818031) = box17503_14_gram727_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a843989184918384a140a193814381a0818031 box17503_14_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a84398 box17503_14_gram727_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a08772859183 box17503_14_gram727_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a9413270 box17503_14_gram727_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a8429692769183 box17503_14_gram727_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa8418490905292a1a251a941a2909580213090a8927691839543 box17503_14_gram727_run40_eq (box17503_14_gram727_run48_eq))))))

def box17503_14_gram727 : Tree 11 := .close 53 0xa8418490905292a1a251a941a2909580213090a892769183954390529781a941324093a842969276918395439781a94193a891834251a94132702150723093a853a850a8a0877285918354a19381a371a941703171a851a843989184918384a140a193814381a0818031
private theorem box17503_14_gram727_checked : box17503_14_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram725_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram727_run (by decide +kernel)

def box17503_14_gram725 : Tree 11 := .split 33 0x91839381918393819183918493819041723084a79184918375a174a140a19381703175a874a871a851a884a7a387a08791835183708387a195a853a8918487a384a1 1 8 (188687280159868) box17503_14_gram726 box17503_14_gram727
private theorem box17503_14_gram725_checked : box17503_14_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram721_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram725_run box17503_14_gram725_left_eq box17503_14_gram725_right_eq box17503_14_gram726_checked box17503_14_gram727_checked

def box17503_14_gram721 : Tree 11 := .split 2 0x87a3a381 8 10 (-40397740279893) box17503_14_gram722 box17503_14_gram725
private theorem box17503_14_gram721_checked : box17503_14_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram720_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram721_run box17503_14_gram721_left_eq box17503_14_gram721_right_eq box17503_14_gram722_checked box17503_14_gram725_checked

private def box17503_14_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram720_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram728_run0 : Option (Grid 11) := box17503_14_gram728_run0Rows.map Grid.ofRows
private theorem box17503_14_gram728_run0_eq : (box17503_14_gram720_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram728_run0 := by decide +kernel

private theorem box17503_14_gram728_run : box17503_14_gram720_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram728_run0 :=
  box17503_14_gram728_run0_eq

private def box17503_14_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram728_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram728_left : Option (Grid 11) := box17503_14_gram728_leftRows.map Grid.ofRows
private theorem box17503_14_gram728_left_eq : splitChild? row17503Orientation.signs box17503_14_gram728_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram728_left := by decide +kernel

private def box17503_14_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram728_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram728_right : Option (Grid 11) := box17503_14_gram728_rightRows.map Grid.ofRows
private theorem box17503_14_gram728_right_eq : splitChild? row17503Orientation.signs box17503_14_gram728_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram728_right := by decide +kernel

private def box17503_14_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram728_left.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8))).map Grid.toRows)
private def box17503_14_gram729_run0 : Option (Grid 11) := box17503_14_gram729_run0Rows.map Grid.ofRows
private theorem box17503_14_gram729_run0_eq : (box17503_14_gram728_left.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8)) = box17503_14_gram729_run0 := by decide +kernel

private theorem box17503_14_gram729_run : box17503_14_gram728_left.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8) = box17503_14_gram729_run0 :=
  box17503_14_gram729_run0_eq

private def box17503_14_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram729_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram729_left : Option (Grid 11) := box17503_14_gram729_leftRows.map Grid.ofRows
private theorem box17503_14_gram729_left_eq : splitChild? row17503Orientation.signs box17503_14_gram729_run0 0 0 1 8 (188687280159868) false = box17503_14_gram729_left := by decide +kernel

private def box17503_14_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram729_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram729_right : Option (Grid 11) := box17503_14_gram729_rightRows.map Grid.ofRows
private theorem box17503_14_gram729_right_eq : splitChild? row17503Orientation.signs box17503_14_gram729_run0 0 0 1 8 (188687280159868) true = box17503_14_gram729_right := by decide +kernel

private def box17503_14_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram729_left.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8a08791849183708387a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram730_run0 : Option (Grid 11) := box17503_14_gram730_run0Rows.map Grid.ofRows
private theorem box17503_14_gram730_run0_eq : (box17503_14_gram729_left.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8a08791849183708387a184a1a0818031)) = box17503_14_gram730_run0 := by decide +kernel

private def box17503_14_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram730_run0.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8))).map Grid.toRows)
private def box17503_14_gram730_run8 : Option (Grid 11) := box17503_14_gram730_run8Rows.map Grid.ofRows
private theorem box17503_14_gram730_run8_eq : (box17503_14_gram730_run0.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8)) = box17503_14_gram730_run8 := by decide +kernel

private def box17503_14_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram730_run8.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a1))).map Grid.toRows)
private def box17503_14_gram730_run16 : Option (Grid 11) := box17503_14_gram730_run16Rows.map Grid.ofRows
private theorem box17503_14_gram730_run16_eq : (box17503_14_gram730_run8.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a1)) = box17503_14_gram730_run16 := by decide +kernel

private def box17503_14_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram730_run16.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251))).map Grid.toRows)
private def box17503_14_gram730_run24 : Option (Grid 11) := box17503_14_gram730_run24Rows.map Grid.ofRows
private theorem box17503_14_gram730_run24_eq : (box17503_14_gram730_run16.bind (run row17503Orientation.signs 8 0x439292a142a12130321021a942969276a2857285978193814251)) = box17503_14_gram730_run24 := by decide +kernel

private def box17503_14_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram730_run24.bind (run row17503Orientation.signs 5 0x439292a142a121303210))).map Grid.toRows)
private def box17503_14_gram730_run32 : Option (Grid 11) := box17503_14_gram730_run32Rows.map Grid.ofRows
private theorem box17503_14_gram730_run32_eq : (box17503_14_gram730_run24.bind (run row17503Orientation.signs 5 0x439292a142a121303210)) = box17503_14_gram730_run32 := by decide +kernel

private theorem box17503_14_gram730_run : box17503_14_gram729_left.bind (run row17503Orientation.signs 37 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8a08791849183708387a184a1a0818031) = box17503_14_gram730_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8a08791849183708387a184a1a0818031 box17503_14_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8 box17503_14_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a1 box17503_14_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x439292a142a12130321021a942969276a2857285978193814251 box17503_14_gram730_run24_eq (box17503_14_gram730_run32_eq))))

def box17503_14_gram730 : Tree 11 := .close 37 0x439292a142a12130321021a942969276a2857285978193814251a94182a0a2859183938182a0918375a154a193814381a251215071a851a850a8a08791849183708387a184a1a0818031
private theorem box17503_14_gram730_checked : box17503_14_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram729_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram730_run (by decide +kernel)

private def box17503_14_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram729_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839381918393819183938191839381918390319384918484a1a38143818031))).map Grid.toRows)
private def box17503_14_gram731_run0 : Option (Grid 11) := box17503_14_gram731_run0Rows.map Grid.ofRows
private theorem box17503_14_gram731_run0_eq : (box17503_14_gram729_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839381918393819183938191839381918390319384918484a1a38143818031)) = box17503_14_gram731_run0 := by decide +kernel

private def box17503_14_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram731_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839381918393819183938191839381))).map Grid.toRows)
private def box17503_14_gram731_run8 : Option (Grid 11) := box17503_14_gram731_run8Rows.map Grid.ofRows
private theorem box17503_14_gram731_run8_eq : (box17503_14_gram731_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839381918393819183938191839381)) = box17503_14_gram731_run8 := by decide +kernel

private def box17503_14_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram731_run8.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_14_gram731_run16 : Option (Grid 11) := box17503_14_gram731_run16Rows.map Grid.ofRows
private theorem box17503_14_gram731_run16_eq : (box17503_14_gram731_run8.bind (run row17503Orientation.signs 6 0x918393a8a941918393a8a941)) = box17503_14_gram731_run16 := by decide +kernel

private theorem box17503_14_gram731_run : box17503_14_gram729_right.bind (run row17503Orientation.signs 22 0x918393a8a941918393a8a94191839381918393819183938191839381918390319384918484a1a38143818031) = box17503_14_gram731_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x918393a8a941918393a8a94191839381918393819183938191839381918390319384918484a1a38143818031 box17503_14_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x918393a8a941918393a8a94191839381918393819183938191839381 box17503_14_gram731_run8_eq (box17503_14_gram731_run16_eq))

private def box17503_14_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram731_run16 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram731_left : Option (Grid 11) := box17503_14_gram731_leftRows.map Grid.ofRows
private theorem box17503_14_gram731_left_eq : splitChild? row17503Orientation.signs box17503_14_gram731_run16 0 0 1 10 (95875114386181) false = box17503_14_gram731_left := by decide +kernel

private def box17503_14_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram731_run16 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram731_right : Option (Grid 11) := box17503_14_gram731_rightRows.map Grid.ofRows
private theorem box17503_14_gram731_right_eq : splitChild? row17503Orientation.signs box17503_14_gram731_run16 0 0 1 10 (95875114386181) true = box17503_14_gram731_right := by decide +kernel

private def box17503_14_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram731_left.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a850a8918487a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram732_run0 : Option (Grid 11) := box17503_14_gram732_run0Rows.map Grid.ofRows
private theorem box17503_14_gram732_run0_eq : (box17503_14_gram731_left.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a850a8918487a184a140a1a381a081a941)) = box17503_14_gram732_run0 := by decide +kernel

private def box17503_14_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram732_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a8))).map Grid.toRows)
private def box17503_14_gram732_run8 : Option (Grid 11) := box17503_14_gram732_run8Rows.map Grid.ofRows
private theorem box17503_14_gram732_run8_eq : (box17503_14_gram732_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a8)) = box17503_14_gram732_run8 := by decide +kernel

private def box17503_14_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram732_run8.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a1))).map Grid.toRows)
private def box17503_14_gram732_run16 : Option (Grid 11) := box17503_14_gram732_run16Rows.map Grid.ofRows
private theorem box17503_14_gram732_run16_eq : (box17503_14_gram732_run8.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a1)) = box17503_14_gram732_run16 := by decide +kernel

private def box17503_14_gram732_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram732_run16.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183))).map Grid.toRows)
private def box17503_14_gram732_run24 : Option (Grid 11) := box17503_14_gram732_run24Rows.map Grid.ofRows
private theorem box17503_14_gram732_run24_eq : (box17503_14_gram732_run16.bind (run row17503Orientation.signs 8 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183)) = box17503_14_gram732_run24 := by decide +kernel

private def box17503_14_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram732_run24.bind (run row17503Orientation.signs 7 0x843043104098905295a892769543))).map Grid.toRows)
private def box17503_14_gram732_run32 : Option (Grid 11) := box17503_14_gram732_run32Rows.map Grid.ofRows
private theorem box17503_14_gram732_run32_eq : (box17503_14_gram732_run24.bind (run row17503Orientation.signs 7 0x843043104098905295a892769543)) = box17503_14_gram732_run32 := by decide +kernel

private theorem box17503_14_gram732_run : box17503_14_gram731_left.bind (run row17503Orientation.signs 39 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a850a8918487a184a140a1a381a081a941) = box17503_14_gram732_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a850a8918487a184a140a1a381a081a941 box17503_14_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a8 box17503_14_gram732_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a1 box17503_14_gram732_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183 box17503_14_gram732_run24_eq (box17503_14_gram732_run32_eq))))

def box17503_14_gram732 : Tree 11 := .close 39 0x843043104098905295a89276954397a1a98093a8905292a1a94192769183954397a893a87251a941918397a175a154a14381a251215093a853a871a851a850a8918487a184a140a1a381a081a941
private theorem box17503_14_gram732_checked : box17503_14_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram732_run (by decide +kernel)

private def box17503_14_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram731_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a8918497a184a1a381a941))).map Grid.toRows)
private def box17503_14_gram733_run0 : Option (Grid 11) := box17503_14_gram733_run0Rows.map Grid.ofRows
private theorem box17503_14_gram733_run0_eq : (box17503_14_gram731_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a8918497a184a1a381a941)) = box17503_14_gram733_run0 := by decide +kernel

private def box17503_14_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram733_run0.bind (run row17503Orientation.signs 7 0x93a89183a94193a89183a94193a8))).map Grid.toRows)
private def box17503_14_gram733_run8 : Option (Grid 11) := box17503_14_gram733_run8Rows.map Grid.ofRows
private theorem box17503_14_gram733_run8_eq : (box17503_14_gram733_run0.bind (run row17503Orientation.signs 7 0x93a89183a94193a89183a94193a8)) = box17503_14_gram733_run8 := by decide +kernel

private theorem box17503_14_gram733_run : box17503_14_gram731_right.bind (run row17503Orientation.signs 15 0x93a89183a94193a89183a94193a89183a94193a8918497a184a1a381a941) = box17503_14_gram733_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a89183a94193a89183a94193a89183a94193a8918497a184a1a381a941 box17503_14_gram733_run0_eq (box17503_14_gram733_run8_eq)

private def box17503_14_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram733_run8 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram733_left : Option (Grid 11) := box17503_14_gram733_leftRows.map Grid.ofRows
private theorem box17503_14_gram733_left_eq : splitChild? row17503Orientation.signs box17503_14_gram733_run8 0 0 8 10 (-46561892958370) false = box17503_14_gram733_left := by decide +kernel

private def box17503_14_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram733_run8 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram733_right : Option (Grid 11) := box17503_14_gram733_rightRows.map Grid.ofRows
private theorem box17503_14_gram733_right_eq : splitChild? row17503Orientation.signs box17503_14_gram733_run8 0 0 8 10 (-46561892958370) true = box17503_14_gram733_right := by decide +kernel

private def box17503_14_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram733_left.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_14_gram734_run0 : Option (Grid 11) := box17503_14_gram734_run0Rows.map Grid.ofRows
private theorem box17503_14_gram734_run0_eq : (box17503_14_gram733_left.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941)) = box17503_14_gram734_run0 := by decide +kernel

private def box17503_14_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram734_run0.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a9412150))).map Grid.toRows)
private def box17503_14_gram734_run8 : Option (Grid 11) := box17503_14_gram734_run8Rows.map Grid.ofRows
private theorem box17503_14_gram734_run8_eq : (box17503_14_gram734_run0.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a9412150)) = box17503_14_gram734_run8 := by decide +kernel

private def box17503_14_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram734_run8.bind (run row17503Orientation.signs 2 0x92a8a298))).map Grid.toRows)
private def box17503_14_gram734_run16 : Option (Grid 11) := box17503_14_gram734_run16Rows.map Grid.ofRows
private theorem box17503_14_gram734_run16_eq : (box17503_14_gram734_run8.bind (run row17503Orientation.signs 2 0x92a8a298)) = box17503_14_gram734_run16 := by decide +kernel

private theorem box17503_14_gram734_run : box17503_14_gram733_left.bind (run row17503Orientation.signs 18 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941) = box17503_14_gram734_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941 box17503_14_gram734_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a29882a77296927692a1a2517251a9412150 box17503_14_gram734_run8_eq (box17503_14_gram734_run16_eq))

def box17503_14_gram734 : Tree 11 := .close 18 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941
private theorem box17503_14_gram734_checked : box17503_14_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram733_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram734_run (by decide +kernel)

private def box17503_14_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram733_right.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a89184918387a184a1a081a941))).map Grid.toRows)
private def box17503_14_gram735_run0 : Option (Grid 11) := box17503_14_gram735_run0Rows.map Grid.ofRows
private theorem box17503_14_gram735_run0_eq : (box17503_14_gram733_right.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a89184918387a184a1a081a941)) = box17503_14_gram735_run0 := by decide +kernel

private def box17503_14_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram735_run0.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_14_gram735_run8 : Option (Grid 11) := box17503_14_gram735_run8Rows.map Grid.ofRows
private theorem box17503_14_gram735_run8_eq : (box17503_14_gram735_run0.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a8)) = box17503_14_gram735_run8 := by decide +kernel

private def box17503_14_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram735_run8.bind (run row17503Orientation.signs 4 0x92a8a29882a77296))).map Grid.toRows)
private def box17503_14_gram735_run16 : Option (Grid 11) := box17503_14_gram735_run16Rows.map Grid.ofRows
private theorem box17503_14_gram735_run16_eq : (box17503_14_gram735_run8.bind (run row17503Orientation.signs 4 0x92a8a29882a77296)) = box17503_14_gram735_run16 := by decide +kernel

private theorem box17503_14_gram735_run : box17503_14_gram733_right.bind (run row17503Orientation.signs 20 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a89184918387a184a1a081a941) = box17503_14_gram735_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a89184918387a184a1a081a941 box17503_14_gram735_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92a8a29882a77296927692a1a2517251a941215097a875a8 box17503_14_gram735_run8_eq (box17503_14_gram735_run16_eq))

def box17503_14_gram735 : Tree 11 := .close 20 0x92a8a29882a77296927692a1a2517251a941215097a875a851a850a89184918387a184a1a081a941
private theorem box17503_14_gram735_checked : box17503_14_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram733_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram735_run (by decide +kernel)

def box17503_14_gram733 : Tree 11 := .split 15 0x93a89183a94193a89183a94193a89183a94193a8918497a184a1a381a941 8 10 (-46561892958370) box17503_14_gram734 box17503_14_gram735
private theorem box17503_14_gram733_checked : box17503_14_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram731_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram733_run box17503_14_gram733_left_eq box17503_14_gram733_right_eq box17503_14_gram734_checked box17503_14_gram735_checked

def box17503_14_gram731 : Tree 11 := .split 22 0x918393a8a941918393a8a94191839381918393819183938191839381918390319384918484a1a38143818031 1 10 (95875114386181) box17503_14_gram732 box17503_14_gram733
private theorem box17503_14_gram731_checked : box17503_14_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram729_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram731_run box17503_14_gram731_left_eq box17503_14_gram731_right_eq box17503_14_gram732_checked box17503_14_gram733_checked

def box17503_14_gram729 : Tree 11 := .split 6 0xa087708387a187a575a151a8 1 8 (188687280159868) box17503_14_gram730 box17503_14_gram731
private theorem box17503_14_gram729_checked : box17503_14_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram728_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram729_run box17503_14_gram729_left_eq box17503_14_gram729_right_eq box17503_14_gram730_checked box17503_14_gram731_checked

private def box17503_14_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram728_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381904140a1a0879183708387a19381745195a854a851a8918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_14_gram736_run0 : Option (Grid 11) := box17503_14_gram736_run0Rows.map Grid.ofRows
private theorem box17503_14_gram736_run0_eq : (box17503_14_gram728_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381904140a1a0879183708387a19381745195a854a851a8918487a3918384a1a381a081)) = box17503_14_gram736_run0 := by decide +kernel

private def box17503_14_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram736_run0.bind (run row17503Orientation.signs 8 0x918393819183938191839381904140a1a0879183708387a19381745195a8))).map Grid.toRows)
private def box17503_14_gram736_run8 : Option (Grid 11) := box17503_14_gram736_run8Rows.map Grid.ofRows
private theorem box17503_14_gram736_run8_eq : (box17503_14_gram736_run0.bind (run row17503Orientation.signs 8 0x918393819183938191839381904140a1a0879183708387a19381745195a8)) = box17503_14_gram736_run8 := by decide +kernel

private def box17503_14_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram736_run8.bind (run row17503Orientation.signs 7 0x9183938191839381918393819041))).map Grid.toRows)
private def box17503_14_gram736_run16 : Option (Grid 11) := box17503_14_gram736_run16Rows.map Grid.ofRows
private theorem box17503_14_gram736_run16_eq : (box17503_14_gram736_run8.bind (run row17503Orientation.signs 7 0x9183938191839381918393819041)) = box17503_14_gram736_run16 := by decide +kernel

private theorem box17503_14_gram736_run : box17503_14_gram728_right.bind (run row17503Orientation.signs 23 0x918393819183938191839381904140a1a0879183708387a19381745195a854a851a8918487a3918384a1a381a081) = box17503_14_gram736_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x918393819183938191839381904140a1a0879183708387a19381745195a854a851a8918487a3918384a1a381a081 box17503_14_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x918393819183938191839381904140a1a0879183708387a19381745195a8 box17503_14_gram736_run8_eq (box17503_14_gram736_run16_eq))

private def box17503_14_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram736_run16 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram736_left : Option (Grid 11) := box17503_14_gram736_leftRows.map Grid.ofRows
private theorem box17503_14_gram736_left_eq : splitChild? row17503Orientation.signs box17503_14_gram736_run16 0 0 1 8 (188687280159868) false = box17503_14_gram736_left := by decide +kernel

private def box17503_14_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram736_run16 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram736_right : Option (Grid 11) := box17503_14_gram736_rightRows.map Grid.ofRows
private theorem box17503_14_gram736_right_eq : splitChild? row17503Orientation.signs box17503_14_gram736_run16 0 0 1 8 (188687280159868) true = box17503_14_gram736_right := by decide +kernel

private def box17503_14_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram736_left.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_14_gram737_run0 : Option (Grid 11) := box17503_14_gram737_run0Rows.map Grid.ofRows
private theorem box17503_14_gram737_run0_eq : (box17503_14_gram736_left.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a08791849183708387a184a140a19381a0818031)) = box17503_14_gram737_run0 := by decide +kernel

private def box17503_14_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram737_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a0879184))).map Grid.toRows)
private def box17503_14_gram737_run8 : Option (Grid 11) := box17503_14_gram737_run8Rows.map Grid.ofRows
private theorem box17503_14_gram737_run8_eq : (box17503_14_gram737_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a0879184)) = box17503_14_gram737_run8 := by decide +kernel

private def box17503_14_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram737_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a251))).map Grid.toRows)
private def box17503_14_gram737_run16 : Option (Grid 11) := box17503_14_gram737_run16Rows.map Grid.ofRows
private theorem box17503_14_gram737_run16_eq : (box17503_14_gram737_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a251)) = box17503_14_gram737_run16 := by decide +kernel

private def box17503_14_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram737_run16.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a087))).map Grid.toRows)
private def box17503_14_gram737_run24 : Option (Grid 11) := box17503_14_gram737_run24Rows.map Grid.ofRows
private theorem box17503_14_gram737_run24_eq : (box17503_14_gram737_run16.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a087)) = box17503_14_gram737_run24 := by decide +kernel

private def box17503_14_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram737_run24.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a19781))).map Grid.toRows)
private def box17503_14_gram737_run32 : Option (Grid 11) := box17503_14_gram737_run32Rows.map Grid.ofRows
private theorem box17503_14_gram737_run32_eq : (box17503_14_gram737_run24.bind (run row17503Orientation.signs 8 0x409880949052923121a0324042969276a2857285954340a19781)) = box17503_14_gram737_run32 := by decide +kernel

private def box17503_14_gram737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram737_run32.bind (run row17503Orientation.signs 5 0x409880949052923121a0))).map Grid.toRows)
private def box17503_14_gram737_run40 : Option (Grid 11) := box17503_14_gram737_run40Rows.map Grid.ofRows
private theorem box17503_14_gram737_run40_eq : (box17503_14_gram737_run32.bind (run row17503Orientation.signs 5 0x409880949052923121a0)) = box17503_14_gram737_run40 := by decide +kernel

private theorem box17503_14_gram737_run : box17503_14_gram736_left.bind (run row17503Orientation.signs 45 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a08791849183708387a184a140a19381a0818031) = box17503_14_gram737_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a08791849183708387a184a140a19381a0818031 box17503_14_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a0879184 box17503_14_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a251 box17503_14_gram737_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a087 box17503_14_gram737_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x409880949052923121a0324042969276a2857285954340a19781 box17503_14_gram737_run32_eq (box17503_14_gram737_run40_eq)))))

def box17503_14_gram737 : Tree 11 := .close 45 0x409880949052923121a0324042969276a2857285954340a197819381438184a082a042a053a850a8a0879184918375a154a140a19381a371a25184a0215071a851a870a850a8a08791849183708387a184a140a19381a0818031
private theorem box17503_14_gram737_checked : box17503_14_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram736_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram737_run (by decide +kernel)

private def box17503_14_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram736_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183a0879381a38051a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram738_run0 : Option (Grid 11) := box17503_14_gram738_run0Rows.map Grid.ofRows
private theorem box17503_14_gram738_run0_eq : (box17503_14_gram736_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183a0879381a38051a870a89184918384a1a3819381a0818031)) = box17503_14_gram738_run0 := by decide +kernel

private def box17503_14_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram738_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183a0879381a38051a8))).map Grid.toRows)
private def box17503_14_gram738_run8 : Option (Grid 11) := box17503_14_gram738_run8Rows.map Grid.ofRows
private theorem box17503_14_gram738_run8_eq : (box17503_14_gram738_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183a0879381a38051a8)) = box17503_14_gram738_run8 := by decide +kernel

private def box17503_14_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram738_run8.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_14_gram738_run16 : Option (Grid 11) := box17503_14_gram738_run16Rows.map Grid.ofRows
private theorem box17503_14_gram738_run16_eq : (box17503_14_gram738_run8.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_14_gram738_run16 := by decide +kernel

private theorem box17503_14_gram738_run : box17503_14_gram736_right.bind (run row17503Orientation.signs 18 0x93a8a941918393a8a9419183a0879381a38051a870a89184918384a1a3819381a0818031) = box17503_14_gram738_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a941918393a8a9419183a0879381a38051a870a89184918384a1a3819381a0818031 box17503_14_gram738_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a8a9419183a0879381a38051a8 box17503_14_gram738_run8_eq (box17503_14_gram738_run16_eq))

private def box17503_14_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram738_run16 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram738_left : Option (Grid 11) := box17503_14_gram738_leftRows.map Grid.ofRows
private theorem box17503_14_gram738_left_eq : splitChild? row17503Orientation.signs box17503_14_gram738_run16 0 0 1 10 (95875114386181) false = box17503_14_gram738_left := by decide +kernel

private def box17503_14_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram738_run16 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram738_right : Option (Grid 11) := box17503_14_gram738_rightRows.map Grid.ofRows
private theorem box17503_14_gram738_right_eq : splitChild? row17503Orientation.signs box17503_14_gram738_run16 0 0 1 10 (95875114386181) true = box17503_14_gram738_right := by decide +kernel

private def box17503_14_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram738_left.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a0879184918387a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram739_run0 : Option (Grid 11) := box17503_14_gram739_run0Rows.map Grid.ofRows
private theorem box17503_14_gram739_run0_eq : (box17503_14_gram738_left.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a0879184918387a184a154a1a381a081a941)) = box17503_14_gram739_run0 := by decide +kernel

private def box17503_14_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run0.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a087))).map Grid.toRows)
private def box17503_14_gram739_run8 : Option (Grid 11) := box17503_14_gram739_run8Rows.map Grid.ofRows
private theorem box17503_14_gram739_run8_eq : (box17503_14_gram739_run0.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a087)) = box17503_14_gram739_run8 := by decide +kernel

private def box17503_14_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run8.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a8))).map Grid.toRows)
private def box17503_14_gram739_run16 : Option (Grid 11) := box17503_14_gram739_run16Rows.map Grid.ofRows
private theorem box17503_14_gram739_run16_eq : (box17503_14_gram739_run8.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a8)) = box17503_14_gram739_run16 := by decide +kernel

private def box17503_14_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run16.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a1))).map Grid.toRows)
private def box17503_14_gram739_run24 : Option (Grid 11) := box17503_14_gram739_run24Rows.map Grid.ofRows
private theorem box17503_14_gram739_run24_eq : (box17503_14_gram739_run16.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a1)) = box17503_14_gram739_run24 := by decide +kernel

private def box17503_14_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run24.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a9413240))).map Grid.toRows)
private def box17503_14_gram739_run32 : Option (Grid 11) := box17503_14_gram739_run32Rows.map Grid.ofRows
private theorem box17503_14_gram739_run32_eq : (box17503_14_gram739_run24.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a9413240)) = box17503_14_gram739_run32 := by decide +kernel

private def box17503_14_gram739_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run32.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a941))).map Grid.toRows)
private def box17503_14_gram739_run40 : Option (Grid 11) := box17503_14_gram739_run40Rows.map Grid.ofRows
private theorem box17503_14_gram739_run40_eq : (box17503_14_gram739_run32.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a941)) = box17503_14_gram739_run40 := by decide +kernel

private def box17503_14_gram739_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run40.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a8))).map Grid.toRows)
private def box17503_14_gram739_run48 : Option (Grid 11) := box17503_14_gram739_run48Rows.map Grid.ofRows
private theorem box17503_14_gram739_run48_eq : (box17503_14_gram739_run40.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a8)) = box17503_14_gram739_run48 := by decide +kernel

private def box17503_14_gram739_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run48.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a94121303210729692762193))).map Grid.toRows)
private def box17503_14_gram739_run56 : Option (Grid 11) := box17503_14_gram739_run56Rows.map Grid.ofRows
private theorem box17503_14_gram739_run56_eq : (box17503_14_gram739_run48.bind (run row17503Orientation.signs 8 0x4098906292a1a271a251a94121303210729692762193)) = box17503_14_gram739_run56 := by decide +kernel

private def box17503_14_gram739_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram739_run56.bind (run row17503Orientation.signs 3 0x4098906292a1))).map Grid.toRows)
private def box17503_14_gram739_run64 : Option (Grid 11) := box17503_14_gram739_run64Rows.map Grid.ofRows
private theorem box17503_14_gram739_run64_eq : (box17503_14_gram739_run56.bind (run row17503Orientation.signs 3 0x4098906292a1)) = box17503_14_gram739_run64 := by decide +kernel

private theorem box17503_14_gram739_run : box17503_14_gram738_left.bind (run row17503Orientation.signs 67 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a0879184918387a184a154a1a381a081a941) = box17503_14_gram739_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a0879184918387a184a154a1a381a081a941 box17503_14_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a087 box17503_14_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a8 box17503_14_gram739_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a1 box17503_14_gram739_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a9413240 box17503_14_gram739_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a941 box17503_14_gram739_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a8 box17503_14_gram739_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x4098906292a1a271a251a94121303210729692762193 box17503_14_gram739_run56_eq (box17503_14_gram739_run64_eq))))))))

def box17503_14_gram739 : Tree 11 := .close 67 0x4098906292a1a271a251a9412130321072969276219391839243607272513240213097a893a872969276427692a1a25172514251a9413240213097a8729691834251a941324097a893a83254918375a174a154a192a140a14381a371a2514251a941215093a853a871a851a870a850a84398a387a0879184918387a184a154a1a381a081a941
private theorem box17503_14_gram739_checked : box17503_14_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram738_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram739_run (by decide +kernel)

private def box17503_14_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram738_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a84381a941918484a1a381))).map Grid.toRows)
private def box17503_14_gram740_run0 : Option (Grid 11) := box17503_14_gram740_run0Rows.map Grid.ofRows
private theorem box17503_14_gram740_run0_eq : (box17503_14_gram738_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a84381a941918484a1a381)) = box17503_14_gram740_run0 := by decide +kernel

private def box17503_14_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram740_run0.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_14_gram740_run8 : Option (Grid 11) := box17503_14_gram740_run8Rows.map Grid.ofRows
private theorem box17503_14_gram740_run8_eq : (box17503_14_gram740_run0.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_14_gram740_run8 := by decide +kernel

private theorem box17503_14_gram740_run : box17503_14_gram738_right.bind (run row17503Orientation.signs 10 0x918393a8a941918393a84381a941918484a1a381) = box17503_14_gram740_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918393a84381a941918484a1a381 box17503_14_gram740_run0_eq (box17503_14_gram740_run8_eq)

private def box17503_14_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram740_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram740_left : Option (Grid 11) := box17503_14_gram740_leftRows.map Grid.ofRows
private theorem box17503_14_gram740_left_eq : splitChild? row17503Orientation.signs box17503_14_gram740_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram740_left := by decide +kernel

private def box17503_14_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram740_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram740_right : Option (Grid 11) := box17503_14_gram740_rightRows.map Grid.ofRows
private theorem box17503_14_gram740_right_eq : splitChild? row17503Orientation.signs box17503_14_gram740_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram740_right := by decide +kernel

private def box17503_14_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram740_left.bind (run row17503Orientation.signs 8 0x752121305120321021a9a2877296927675a192a1a2517251a941215097a875a871a851a850a8918484a1a941))).map Grid.toRows)
private def box17503_14_gram741_run0 : Option (Grid 11) := box17503_14_gram741_run0Rows.map Grid.ofRows
private theorem box17503_14_gram741_run0_eq : (box17503_14_gram740_left.bind (run row17503Orientation.signs 8 0x752121305120321021a9a2877296927675a192a1a2517251a941215097a875a871a851a850a8918484a1a941)) = box17503_14_gram741_run0 := by decide +kernel

private def box17503_14_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram741_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a9a2877296927675a192a1a2517251a9412150))).map Grid.toRows)
private def box17503_14_gram741_run8 : Option (Grid 11) := box17503_14_gram741_run8Rows.map Grid.ofRows
private theorem box17503_14_gram741_run8_eq : (box17503_14_gram741_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a9a2877296927675a192a1a2517251a9412150)) = box17503_14_gram741_run8 := by decide +kernel

private def box17503_14_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram741_run8.bind (run row17503Orientation.signs 6 0x752121305120321021a9a287))).map Grid.toRows)
private def box17503_14_gram741_run16 : Option (Grid 11) := box17503_14_gram741_run16Rows.map Grid.ofRows
private theorem box17503_14_gram741_run16_eq : (box17503_14_gram741_run8.bind (run row17503Orientation.signs 6 0x752121305120321021a9a287)) = box17503_14_gram741_run16 := by decide +kernel

private theorem box17503_14_gram741_run : box17503_14_gram740_left.bind (run row17503Orientation.signs 22 0x752121305120321021a9a2877296927675a192a1a2517251a941215097a875a871a851a850a8918484a1a941) = box17503_14_gram741_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x752121305120321021a9a2877296927675a192a1a2517251a941215097a875a871a851a850a8918484a1a941 box17503_14_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x752121305120321021a9a2877296927675a192a1a2517251a9412150 box17503_14_gram741_run8_eq (box17503_14_gram741_run16_eq))

def box17503_14_gram741 : Tree 11 := .close 22 0x752121305120321021a9a2877296927675a192a1a2517251a941215097a875a871a851a850a8918484a1a941
private theorem box17503_14_gram741_checked : box17503_14_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram741_run (by decide +kernel)

private def box17503_14_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram740_right.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a851a850a8a087918487a184a1a081a941))).map Grid.toRows)
private def box17503_14_gram742_run0 : Option (Grid 11) := box17503_14_gram742_run0Rows.map Grid.ofRows
private theorem box17503_14_gram742_run0_eq : (box17503_14_gram740_right.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a851a850a8a087918487a184a1a081a941)) = box17503_14_gram742_run0 := by decide +kernel

private def box17503_14_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram742_run0.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a8))).map Grid.toRows)
private def box17503_14_gram742_run8 : Option (Grid 11) := box17503_14_gram742_run8Rows.map Grid.ofRows
private theorem box17503_14_gram742_run8_eq : (box17503_14_gram742_run0.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a8)) = box17503_14_gram742_run8 := by decide +kernel

private def box17503_14_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram742_run8.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2512130321021a9a2877296927692a1a251))).map Grid.toRows)
private def box17503_14_gram742_run16 : Option (Grid 11) := box17503_14_gram742_run16Rows.map Grid.ofRows
private theorem box17503_14_gram742_run16_eq : (box17503_14_gram742_run8.bind (run row17503Orientation.signs 8 0x943242a1a2913291a2512130321021a9a2877296927692a1a251)) = box17503_14_gram742_run16 := by decide +kernel

private def box17503_14_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram742_run16.bind (run row17503Orientation.signs 5 0x943242a1a2913291a251))).map Grid.toRows)
private def box17503_14_gram742_run24 : Option (Grid 11) := box17503_14_gram742_run24Rows.map Grid.ofRows
private theorem box17503_14_gram742_run24_eq : (box17503_14_gram742_run16.bind (run row17503Orientation.signs 5 0x943242a1a2913291a251)) = box17503_14_gram742_run24 := by decide +kernel

private theorem box17503_14_gram742_run : box17503_14_gram740_right.bind (run row17503Orientation.signs 29 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a851a850a8a087918487a184a1a081a941) = box17503_14_gram742_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a851a850a8a087918487a184a1a081a941 box17503_14_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a8 box17503_14_gram742_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x943242a1a2913291a2512130321021a9a2877296927692a1a251 box17503_14_gram742_run16_eq (box17503_14_gram742_run24_eq)))

def box17503_14_gram742 : Tree 11 := .close 29 0x943242a1a2913291a2512130321021a9a2877296927692a1a25172514251a941215097a875a893a871a851a850a8a087918487a184a1a081a941
private theorem box17503_14_gram742_checked : box17503_14_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram742_run (by decide +kernel)

def box17503_14_gram740 : Tree 11 := .split 10 0x918393a8a941918393a84381a941918484a1a381 8 10 (-34233587601417) box17503_14_gram741 box17503_14_gram742
private theorem box17503_14_gram740_checked : box17503_14_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram740_run box17503_14_gram740_left_eq box17503_14_gram740_right_eq box17503_14_gram741_checked box17503_14_gram742_checked

def box17503_14_gram738 : Tree 11 := .split 18 0x93a8a941918393a8a9419183a0879381a38051a870a89184918384a1a3819381a0818031 1 10 (95875114386181) box17503_14_gram739 box17503_14_gram740
private theorem box17503_14_gram738_checked : box17503_14_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram738_run box17503_14_gram738_left_eq box17503_14_gram738_right_eq box17503_14_gram739_checked box17503_14_gram740_checked

def box17503_14_gram736 : Tree 11 := .split 23 0x918393819183938191839381904140a1a0879183708387a19381745195a854a851a8918487a3918384a1a381a081 1 8 (188687280159868) box17503_14_gram737 box17503_14_gram738
private theorem box17503_14_gram736_checked : box17503_14_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram728_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram736_run box17503_14_gram736_left_eq box17503_14_gram736_right_eq box17503_14_gram737_checked box17503_14_gram738_checked

def box17503_14_gram728 : Tree 11 := .split 1 0x51a4 8 10 (-40397740279893) box17503_14_gram729 box17503_14_gram736
private theorem box17503_14_gram728_checked : box17503_14_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram720_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram728_run box17503_14_gram728_left_eq box17503_14_gram728_right_eq box17503_14_gram729_checked box17503_14_gram736_checked

def box17503_14_gram720 : Tree 11 := .split 1 0x8431 1 10 (89710961707705) box17503_14_gram721 box17503_14_gram728
private theorem box17503_14_gram720_checked : box17503_14_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram714_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram720_run box17503_14_gram720_left_eq box17503_14_gram720_right_eq box17503_14_gram721_checked box17503_14_gram728_checked

def box17503_14_gram714 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram715 box17503_14_gram720
theorem box17503_14_gram714_checked : box17503_14_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram713_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram714_run box17503_14_gram714_left_eq box17503_14_gram714_right_eq box17503_14_gram715_checked box17503_14_gram720_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
