module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram648_run : box17503_13_gram647_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram647_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram647_left

private def box17503_13_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram647_left 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram648_left : Option (Grid 11) := box17503_13_gram648_leftRows.map Grid.ofRows
private theorem box17503_13_gram648_left_eq : splitChild? row17503Orientation.signs box17503_13_gram647_left 0 0 1 10 (76457783358413) false = box17503_13_gram648_left := by decide +kernel

private def box17503_13_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram647_left 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram648_right : Option (Grid 11) := box17503_13_gram648_rightRows.map Grid.ofRows
private theorem box17503_13_gram648_right_eq : splitChild? row17503Orientation.signs box17503_13_gram647_left 0 0 1 10 (76457783358413) true = box17503_13_gram648_right := by decide +kernel

private theorem box17503_13_gram649_run : box17503_13_gram648_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram648_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram648_left

private def box17503_13_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram648_left 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram649_left : Option (Grid 11) := box17503_13_gram649_leftRows.map Grid.ofRows
private theorem box17503_13_gram649_left_eq : splitChild? row17503Orientation.signs box17503_13_gram648_left 0 0 1 8 (176191523173517) false = box17503_13_gram649_left := by decide +kernel

private def box17503_13_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram648_left 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram649_right : Option (Grid 11) := box17503_13_gram649_rightRows.map Grid.ofRows
private theorem box17503_13_gram649_right_eq : splitChild? row17503Orientation.signs box17503_13_gram648_left 0 0 1 8 (176191523173517) true = box17503_13_gram649_right := by decide +kernel

private def box17503_13_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram649_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram650_run0 : Option (Grid 11) := box17503_13_gram650_run0Rows.map Grid.ofRows
private theorem box17503_13_gram650_run0_eq : (box17503_13_gram649_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram650_run0 := by decide +kernel

private theorem box17503_13_gram650_run : box17503_13_gram649_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram650_run0 :=
  box17503_13_gram650_run0_eq

def box17503_13_gram650 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram650_checked : box17503_13_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram650_run (by decide +kernel)

private def box17503_13_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram649_right.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a851a887a3518353a8a38787a3a3818431))).map Grid.toRows)
private def box17503_13_gram651_run0 : Option (Grid 11) := box17503_13_gram651_run0Rows.map Grid.ofRows
private theorem box17503_13_gram651_run0_eq : (box17503_13_gram649_right.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a851a887a3518353a8a38787a3a3818431)) = box17503_13_gram651_run0 := by decide +kernel

private def box17503_13_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run0.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a8))).map Grid.toRows)
private def box17503_13_gram651_run8 : Option (Grid 11) := box17503_13_gram651_run8Rows.map Grid.ofRows
private theorem box17503_13_gram651_run8_eq : (box17503_13_gram651_run0.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a8)) = box17503_13_gram651_run8 := by decide +kernel

private def box17503_13_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run8.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7))).map Grid.toRows)
private def box17503_13_gram651_run16 : Option (Grid 11) := box17503_13_gram651_run16Rows.map Grid.ofRows
private theorem box17503_13_gram651_run16_eq : (box17503_13_gram651_run8.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7)) = box17503_13_gram651_run16 := by decide +kernel

private def box17503_13_gram651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run16.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a17481))).map Grid.toRows)
private def box17503_13_gram651_run24 : Option (Grid 11) := box17503_13_gram651_run24Rows.map Grid.ofRows
private theorem box17503_13_gram651_run24_eq : (box17503_13_gram651_run16.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a17481)) = box17503_13_gram651_run24 := by decide +kernel

private def box17503_13_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run24.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a087))).map Grid.toRows)
private def box17503_13_gram651_run32 : Option (Grid 11) := box17503_13_gram651_run32Rows.map Grid.ofRows
private theorem box17503_13_gram651_run32_eq : (box17503_13_gram651_run24.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a087)) = box17503_13_gram651_run32 := by decide +kernel

private def box17503_13_gram651_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run32.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a2517031))).map Grid.toRows)
private def box17503_13_gram651_run40 : Option (Grid 11) := box17503_13_gram651_run40Rows.map Grid.ofRows
private theorem box17503_13_gram651_run40_eq : (box17503_13_gram651_run32.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a2517031)) = box17503_13_gram651_run40 := by decide +kernel

private def box17503_13_gram651_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run40.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974))).map Grid.toRows)
private def box17503_13_gram651_run48 : Option (Grid 11) := box17503_13_gram651_run48Rows.map Grid.ofRows
private theorem box17503_13_gram651_run48_eq : (box17503_13_gram651_run40.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974)) = box17503_13_gram651_run48 := by decide +kernel

private def box17503_13_gram651_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram651_run48.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251))).map Grid.toRows)
private def box17503_13_gram651_run56 : Option (Grid 11) := box17503_13_gram651_run56Rows.map Grid.ofRows
private theorem box17503_13_gram651_run56_eq : (box17503_13_gram651_run48.bind (run row17503Orientation.signs 8 0x2197918772969276976292a19781a251)) = box17503_13_gram651_run56 := by decide +kernel

private theorem box17503_13_gram651_run : box17503_13_gram649_right.bind (run row17503Orientation.signs 64 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a851a887a3518353a8a38787a3a3818431) = box17503_13_gram651_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a851a887a3518353a8a38787a3a3818431 box17503_13_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a8 box17503_13_gram651_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7 box17503_13_gram651_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a17481 box17503_13_gram651_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a087 box17503_13_gram651_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a2517031 box17503_13_gram651_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x2197918772969276976292a19781a251725121a05187a087927672859184a974 box17503_13_gram651_run48_eq (box17503_13_gram651_run56_eq)))))))

def box17503_13_gram651 : Tree 11 := .close 64 0x2197918772969276976292a19781a251725121a05187a087927672859184a974918375a184a174a197819381a251703182a021a071a884a781a7a1875187a08791849183a08387a175a184a174a174819381a871a371a25175a871a884a781a7a18751879183708387a175a175a871a851a887a3518353a8a38787a3a3818431
private theorem box17503_13_gram651_checked : box17503_13_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram649_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram651_run (by decide +kernel)

def box17503_13_gram649 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram650 box17503_13_gram651
private theorem box17503_13_gram649_checked : box17503_13_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram648_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram649_run box17503_13_gram649_left_eq box17503_13_gram649_right_eq box17503_13_gram650_checked box17503_13_gram651_checked

private theorem box17503_13_gram652_run : box17503_13_gram648_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram648_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram648_right

private def box17503_13_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram648_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram652_left : Option (Grid 11) := box17503_13_gram652_leftRows.map Grid.ofRows
private theorem box17503_13_gram652_left_eq : splitChild? row17503Orientation.signs box17503_13_gram648_right 0 0 1 8 (176191523173517) false = box17503_13_gram652_left := by decide +kernel

private def box17503_13_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram648_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram652_right : Option (Grid 11) := box17503_13_gram652_rightRows.map Grid.ofRows
private theorem box17503_13_gram652_right_eq : splitChild? row17503Orientation.signs box17503_13_gram648_right 0 0 1 8 (176191523173517) true = box17503_13_gram652_right := by decide +kernel

private def box17503_13_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram652_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a151a851839381a08153a8a083a3818031))).map Grid.toRows)
private def box17503_13_gram653_run0 : Option (Grid 11) := box17503_13_gram653_run0Rows.map Grid.ofRows
private theorem box17503_13_gram653_run0_eq : (box17503_13_gram652_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a151a851839381a08153a8a083a3818031)) = box17503_13_gram653_run0 := by decide +kernel

private def box17503_13_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a1))).map Grid.toRows)
private def box17503_13_gram653_run8 : Option (Grid 11) := box17503_13_gram653_run8Rows.map Grid.ofRows
private theorem box17503_13_gram653_run8_eq : (box17503_13_gram653_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a1)) = box17503_13_gram653_run8 := by decide +kernel

private def box17503_13_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a0877083))).map Grid.toRows)
private def box17503_13_gram653_run16 : Option (Grid 11) := box17503_13_gram653_run16Rows.map Grid.ofRows
private theorem box17503_13_gram653_run16_eq : (box17503_13_gram653_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a0877083)) = box17503_13_gram653_run16 := by decide +kernel

private def box17503_13_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a1))).map Grid.toRows)
private def box17503_13_gram653_run24 : Option (Grid 11) := box17503_13_gram653_run24Rows.map Grid.ofRows
private theorem box17503_13_gram653_run24_eq : (box17503_13_gram653_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a1)) = box17503_13_gram653_run24 := by decide +kernel

private def box17503_13_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run24.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a19781))).map Grid.toRows)
private def box17503_13_gram653_run32 : Option (Grid 11) := box17503_13_gram653_run32Rows.map Grid.ofRows
private theorem box17503_13_gram653_run32_eq : (box17503_13_gram653_run24.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a19781)) = box17503_13_gram653_run32 := by decide +kernel

private def box17503_13_gram653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run32.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a197819381))).map Grid.toRows)
private def box17503_13_gram653_run40 : Option (Grid 11) := box17503_13_gram653_run40Rows.map Grid.ofRows
private theorem box17503_13_gram653_run40_eq : (box17503_13_gram653_run32.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a197819381)) = box17503_13_gram653_run40 := by decide +kernel

private def box17503_13_gram653_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run40.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a0))).map Grid.toRows)
private def box17503_13_gram653_run48 : Option (Grid 11) := box17503_13_gram653_run48Rows.map Grid.ofRows
private theorem box17503_13_gram653_run48_eq : (box17503_13_gram653_run40.bind (run row17503Orientation.signs 8 0x93212130321021a99276a285728597a491a475a19381a92182a021a0)) = box17503_13_gram653_run48 := by decide +kernel

private def box17503_13_gram653_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram653_run48.bind (run row17503Orientation.signs 6 0x93212130321021a99276a285))).map Grid.toRows)
private def box17503_13_gram653_run56 : Option (Grid 11) := box17503_13_gram653_run56Rows.map Grid.ofRows
private theorem box17503_13_gram653_run56_eq : (box17503_13_gram653_run48.bind (run row17503Orientation.signs 6 0x93212130321021a99276a285)) = box17503_13_gram653_run56 := by decide +kernel

private theorem box17503_13_gram653_run : box17503_13_gram652_left.bind (run row17503Orientation.signs 62 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a151a851839381a08153a8a083a3818031) = box17503_13_gram653_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a151a851839381a08153a8a083a3818031 box17503_13_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a1 box17503_13_gram653_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a0877083 box17503_13_gram653_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a1 box17503_13_gram653_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a19781 box17503_13_gram653_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a197819381 box17503_13_gram653_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321021a99276a285728597a491a475a19381a92182a021a0 box17503_13_gram653_run48_eq (box17503_13_gram653_run56_eq)))))))

def box17503_13_gram653 : Tree 11 := .close 62 0x93212130321021a99276a285728597a491a475a19381a92182a021a051879276a2857285918375a19781938182a051879184a974918375a174a197819381a25184a0a18751879184918375a140a175a871a884a7a1875187a087708387a174a1745175a871a887a575a154a151a851839381a08153a8a083a3818031
private theorem box17503_13_gram653_checked : box17503_13_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram652_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram653_run (by decide +kernel)

private def box17503_13_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram652_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram654_run0 : Option (Grid 11) := box17503_13_gram654_run0Rows.map Grid.ofRows
private theorem box17503_13_gram654_run0_eq : (box17503_13_gram652_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram654_run0 := by decide +kernel

private theorem box17503_13_gram654_run : box17503_13_gram652_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram654_run0 :=
  box17503_13_gram654_run0_eq

private def box17503_13_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram654_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram654_left : Option (Grid 11) := box17503_13_gram654_leftRows.map Grid.ofRows
private theorem box17503_13_gram654_left_eq : splitChild? row17503Orientation.signs box17503_13_gram654_run0 0 0 1 10 (88835589508000) false = box17503_13_gram654_left := by decide +kernel

private def box17503_13_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram654_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram654_right : Option (Grid 11) := box17503_13_gram654_rightRows.map Grid.ofRows
private theorem box17503_13_gram654_right_eq : splitChild? row17503Orientation.signs box17503_13_gram654_run0 0 0 1 10 (88835589508000) true = box17503_13_gram654_right := by decide +kernel

private def box17503_13_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram654_left.bind (run row17503Orientation.signs 7 0x9183518353a8918487a384a1a381))).map Grid.toRows)
private def box17503_13_gram655_run0 : Option (Grid 11) := box17503_13_gram655_run0Rows.map Grid.ofRows
private theorem box17503_13_gram655_run0_eq : (box17503_13_gram654_left.bind (run row17503Orientation.signs 7 0x9183518353a8918487a384a1a381)) = box17503_13_gram655_run0 := by decide +kernel

private theorem box17503_13_gram655_run : box17503_13_gram654_left.bind (run row17503Orientation.signs 7 0x9183518353a8918487a384a1a381) = box17503_13_gram655_run0 :=
  box17503_13_gram655_run0_eq

private def box17503_13_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram655_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram655_left : Option (Grid 11) := box17503_13_gram655_leftRows.map Grid.ofRows
private theorem box17503_13_gram655_left_eq : splitChild? row17503Orientation.signs box17503_13_gram655_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram655_left := by decide +kernel

private def box17503_13_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram655_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram655_right : Option (Grid 11) := box17503_13_gram655_rightRows.map Grid.ofRows
private theorem box17503_13_gram655_right_eq : splitChild? row17503Orientation.signs box17503_13_gram655_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram655_right := by decide +kernel

private def box17503_13_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram655_left.bind (run row17503Orientation.signs 8 0x91839381918393819183938190419184918384a7a08775a174a19381a3717451703175a854a871a851a8708387a1))).map Grid.toRows)
private def box17503_13_gram656_run0 : Option (Grid 11) := box17503_13_gram656_run0Rows.map Grid.ofRows
private theorem box17503_13_gram656_run0_eq : (box17503_13_gram655_left.bind (run row17503Orientation.signs 8 0x91839381918393819183938190419184918384a7a08775a174a19381a3717451703175a854a871a851a8708387a1)) = box17503_13_gram656_run0 := by decide +kernel

private def box17503_13_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram656_run0.bind (run row17503Orientation.signs 8 0x91839381918393819183938190419184918384a7a08775a174a19381a371))).map Grid.toRows)
private def box17503_13_gram656_run8 : Option (Grid 11) := box17503_13_gram656_run8Rows.map Grid.ofRows
private theorem box17503_13_gram656_run8_eq : (box17503_13_gram656_run0.bind (run row17503Orientation.signs 8 0x91839381918393819183938190419184918384a7a08775a174a19381a371)) = box17503_13_gram656_run8 := by decide +kernel

private def box17503_13_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram656_run8.bind (run row17503Orientation.signs 7 0x9183938191839381918393819041))).map Grid.toRows)
private def box17503_13_gram656_run16 : Option (Grid 11) := box17503_13_gram656_run16Rows.map Grid.ofRows
private theorem box17503_13_gram656_run16_eq : (box17503_13_gram656_run8.bind (run row17503Orientation.signs 7 0x9183938191839381918393819041)) = box17503_13_gram656_run16 := by decide +kernel

private theorem box17503_13_gram656_run : box17503_13_gram655_left.bind (run row17503Orientation.signs 23 0x91839381918393819183938190419184918384a7a08775a174a19381a3717451703175a854a871a851a8708387a1) = box17503_13_gram656_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x91839381918393819183938190419184918384a7a08775a174a19381a3717451703175a854a871a851a8708387a1 box17503_13_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x91839381918393819183938190419184918384a7a08775a174a19381a371 box17503_13_gram656_run8_eq (box17503_13_gram656_run16_eq))

private def box17503_13_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram656_run16 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram656_left : Option (Grid 11) := box17503_13_gram656_leftRows.map Grid.ofRows
private theorem box17503_13_gram656_left_eq : splitChild? row17503Orientation.signs box17503_13_gram656_run16 0 0 1 8 (188213684013902) false = box17503_13_gram656_left := by decide +kernel

private def box17503_13_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram656_run16 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram656_right : Option (Grid 11) := box17503_13_gram656_rightRows.map Grid.ofRows
private theorem box17503_13_gram656_right_eq : splitChild? row17503Orientation.signs box17503_13_gram656_run16 0 0 1 8 (188213684013902) true = box17503_13_gram656_right := by decide +kernel

private def box17503_13_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram656_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184a974918387a184a197819381a0818031))).map Grid.toRows)
private def box17503_13_gram657_run0 : Option (Grid 11) := box17503_13_gram657_run0Rows.map Grid.ofRows
private theorem box17503_13_gram657_run0_eq : (box17503_13_gram656_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184a974918387a184a197819381a0818031)) = box17503_13_gram657_run0 := by decide +kernel

private def box17503_13_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram657_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184))).map Grid.toRows)
private def box17503_13_gram657_run8 : Option (Grid 11) := box17503_13_gram657_run8Rows.map Grid.ofRows
private theorem box17503_13_gram657_run8_eq : (box17503_13_gram657_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184)) = box17503_13_gram657_run8 := by decide +kernel

private def box17503_13_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram657_run8.bind (run row17503Orientation.signs 6 0x9276728575a192a19781a251))).map Grid.toRows)
private def box17503_13_gram657_run16 : Option (Grid 11) := box17503_13_gram657_run16Rows.map Grid.ofRows
private theorem box17503_13_gram657_run16_eq : (box17503_13_gram657_run8.bind (run row17503Orientation.signs 6 0x9276728575a192a19781a251)) = box17503_13_gram657_run16 := by decide +kernel

private theorem box17503_13_gram657_run : box17503_13_gram656_left.bind (run row17503Orientation.signs 22 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184a974918387a184a197819381a0818031) = box17503_13_gram657_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184a974918387a184a197819381a0818031 box17503_13_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184 box17503_13_gram657_run8_eq (box17503_13_gram657_run16_eq))

def box17503_13_gram657 : Tree 11 := .close 22 0x9276728575a192a19781a25182a0a250215071a850a85187a0879184a974918387a184a197819381a0818031
private theorem box17503_13_gram657_checked : box17503_13_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram656_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram657_run (by decide +kernel)

private def box17503_13_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram656_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a870a850a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_13_gram658_run0 : Option (Grid 11) := box17503_13_gram658_run0Rows.map Grid.ofRows
private theorem box17503_13_gram658_run0_eq : (box17503_13_gram656_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a870a850a89184918384a19381a0818031)) = box17503_13_gram658_run0 := by decide +kernel

private def box17503_13_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram658_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a8))).map Grid.toRows)
private def box17503_13_gram658_run8 : Option (Grid 11) := box17503_13_gram658_run8Rows.map Grid.ofRows
private theorem box17503_13_gram658_run8_eq : (box17503_13_gram658_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a8)) = box17503_13_gram658_run8 := by decide +kernel

private def box17503_13_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram658_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a197819381))).map Grid.toRows)
private def box17503_13_gram658_run16 : Option (Grid 11) := box17503_13_gram658_run16Rows.map Grid.ofRows
private theorem box17503_13_gram658_run16_eq : (box17503_13_gram658_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a197819381)) = box17503_13_gram658_run16 := by decide +kernel

private def box17503_13_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram658_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a087))).map Grid.toRows)
private def box17503_13_gram658_run24 : Option (Grid 11) := box17503_13_gram658_run24Rows.map Grid.ofRows
private theorem box17503_13_gram658_run24_eq : (box17503_13_gram658_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a197814251a94182a0a087)) = box17503_13_gram658_run24 := by decide +kernel

private def box17503_13_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram658_run24.bind (run row17503Orientation.signs 7 0x5420421021a940989276a2857285))).map Grid.toRows)
private def box17503_13_gram658_run32 : Option (Grid 11) := box17503_13_gram658_run32Rows.map Grid.ofRows
private theorem box17503_13_gram658_run32_eq : (box17503_13_gram658_run24.bind (run row17503Orientation.signs 7 0x5420421021a940989276a2857285)) = box17503_13_gram658_run32 := by decide +kernel

private theorem box17503_13_gram658_run : box17503_13_gram656_right.bind (run row17503Orientation.signs 39 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a870a850a89184918384a19381a0818031) = box17503_13_gram658_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a870a850a89184918384a19381a0818031 box17503_13_gram658_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a8 box17503_13_gram658_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a197819381 box17503_13_gram658_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5420421021a940989276a2857285905292a140a197814251a94182a0a087 box17503_13_gram658_run24_eq (box17503_13_gram658_run32_eq))))

def box17503_13_gram658 : Tree 11 := .close 39 0x5420421021a940989276a2857285905292a140a197814251a94182a0a08792769183954397a175a154a1978193814381a2517251a941215053a871a851a870a850a89184918384a19381a0818031
private theorem box17503_13_gram658_checked : box17503_13_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram656_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram658_run (by decide +kernel)

def box17503_13_gram656 : Tree 11 := .split 23 0x91839381918393819183938190419184918384a7a08775a174a19381a3717451703175a854a871a851a8708387a1 1 8 (188213684013902) box17503_13_gram657 box17503_13_gram658
private theorem box17503_13_gram656_checked : box17503_13_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram655_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram656_run box17503_13_gram656_left_eq box17503_13_gram656_right_eq box17503_13_gram657_checked box17503_13_gram658_checked

private def box17503_13_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram655_right.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1938195a853a8918487a3918384a19381))).map Grid.toRows)
private def box17503_13_gram659_run0 : Option (Grid 11) := box17503_13_gram659_run0Rows.map Grid.ofRows
private theorem box17503_13_gram659_run0_eq : (box17503_13_gram655_right.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1938195a853a8918487a3918384a19381)) = box17503_13_gram659_run0 := by decide +kernel

private def box17503_13_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1))).map Grid.toRows)
private def box17503_13_gram659_run8 : Option (Grid 11) := box17503_13_gram659_run8Rows.map Grid.ofRows
private theorem box17503_13_gram659_run8_eq : (box17503_13_gram659_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1)) = box17503_13_gram659_run8 := by decide +kernel

private def box17503_13_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a8))).map Grid.toRows)
private def box17503_13_gram659_run16 : Option (Grid 11) := box17503_13_gram659_run16Rows.map Grid.ofRows
private theorem box17503_13_gram659_run16_eq : (box17503_13_gram659_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a8)) = box17503_13_gram659_run16 := by decide +kernel

private def box17503_13_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a1))).map Grid.toRows)
private def box17503_13_gram659_run24 : Option (Grid 11) := box17503_13_gram659_run24Rows.map Grid.ofRows
private theorem box17503_13_gram659_run24_eq : (box17503_13_gram659_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a1)) = box17503_13_gram659_run24 := by decide +kernel

private def box17503_13_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run24.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a7))).map Grid.toRows)
private def box17503_13_gram659_run32 : Option (Grid 11) := box17503_13_gram659_run32Rows.map Grid.ofRows
private theorem box17503_13_gram659_run32_eq : (box17503_13_gram659_run24.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a7)) = box17503_13_gram659_run32 := by decide +kernel

private def box17503_13_gram659_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run32.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a087))).map Grid.toRows)
private def box17503_13_gram659_run40 : Option (Grid 11) := box17503_13_gram659_run40Rows.map Grid.ofRows
private theorem box17503_13_gram659_run40_eq : (box17503_13_gram659_run32.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a087)) = box17503_13_gram659_run40 := by decide +kernel

private def box17503_13_gram659_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run40.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a0))).map Grid.toRows)
private def box17503_13_gram659_run48 : Option (Grid 11) := box17503_13_gram659_run48Rows.map Grid.ofRows
private theorem box17503_13_gram659_run48_eq : (box17503_13_gram659_run40.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a0)) = box17503_13_gram659_run48 := by decide +kernel

private def box17503_13_gram659_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run48.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285))).map Grid.toRows)
private def box17503_13_gram659_run56 : Option (Grid 11) := box17503_13_gram659_run56Rows.map Grid.ofRows
private theorem box17503_13_gram659_run56_eq : (box17503_13_gram659_run48.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285)) = box17503_13_gram659_run56 := by decide +kernel

private def box17503_13_gram659_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run56.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276))).map Grid.toRows)
private def box17503_13_gram659_run64 : Option (Grid 11) := box17503_13_gram659_run64Rows.map Grid.ofRows
private theorem box17503_13_gram659_run64_eq : (box17503_13_gram659_run56.bind (run row17503Orientation.signs 8 0x9183934292a142a1a25142a0a290a9402130321021a99276)) = box17503_13_gram659_run64 := by decide +kernel

private def box17503_13_gram659_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram659_run64.bind (run row17503Orientation.signs 4 0x9183934292a142a1))).map Grid.toRows)
private def box17503_13_gram659_run72 : Option (Grid 11) := box17503_13_gram659_run72Rows.map Grid.ofRows
private theorem box17503_13_gram659_run72_eq : (box17503_13_gram659_run64.bind (run row17503Orientation.signs 4 0x9183934292a142a1)) = box17503_13_gram659_run72 := by decide +kernel

private theorem box17503_13_gram659_run : box17503_13_gram655_right.bind (run row17503Orientation.signs 76 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1938195a853a8918487a3918384a19381) = box17503_13_gram659_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1938195a853a8918487a3918384a19381 box17503_13_gram659_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1 box17503_13_gram659_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a8 box17503_13_gram659_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a1 box17503_13_gram659_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a7 box17503_13_gram659_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a087 box17503_13_gram659_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a0 box17503_13_gram659_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285 box17503_13_gram659_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934292a142a1a25142a0a290a9402130321021a99276 box17503_13_gram659_run64_eq (box17503_13_gram659_run72_eq)))))))))

def box17503_13_gram659 : Tree 11 := .close 76 0x9183934292a142a1a25142a0a290a9402130321021a99276a2857285905292a182a021a09276a285728575a182a0a285918340a1938182a09580a251213097a890a850a85187a0879184a97475a184a197813270723084a743a781a7518772859184918375a184a174a19381a37190318031703175a874a871a851a884a781a791835183708387a1938195a853a8918487a3918384a19381
private theorem box17503_13_gram659_checked : box17503_13_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram659_run (by decide +kernel)

def box17503_13_gram655 : Tree 11 := .split 7 0x9183518353a8918487a384a1a381 8 10 (-39324364909653) box17503_13_gram656 box17503_13_gram659
private theorem box17503_13_gram655_checked : box17503_13_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram654_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram655_run box17503_13_gram655_left_eq box17503_13_gram655_right_eq box17503_13_gram656_checked box17503_13_gram659_checked

private def box17503_13_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram654_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram660_run0 : Option (Grid 11) := box17503_13_gram660_run0Rows.map Grid.ofRows
private theorem box17503_13_gram660_run0_eq : (box17503_13_gram654_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram660_run0 := by decide +kernel

private theorem box17503_13_gram660_run : box17503_13_gram654_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram660_run0 :=
  box17503_13_gram660_run0_eq

private def box17503_13_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram660_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram660_left : Option (Grid 11) := box17503_13_gram660_leftRows.map Grid.ofRows
private theorem box17503_13_gram660_left_eq : splitChild? row17503Orientation.signs box17503_13_gram660_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram660_left := by decide +kernel

private def box17503_13_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram660_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram660_right : Option (Grid 11) := box17503_13_gram660_rightRows.map Grid.ofRows
private theorem box17503_13_gram660_right_eq : splitChild? row17503Orientation.signs box17503_13_gram660_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram660_right := by decide +kernel

private def box17503_13_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram660_left.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a151a8918484a1))).map Grid.toRows)
private def box17503_13_gram661_run0 : Option (Grid 11) := box17503_13_gram661_run0Rows.map Grid.ofRows
private theorem box17503_13_gram661_run0_eq : (box17503_13_gram660_left.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a151a8918484a1)) = box17503_13_gram661_run0 := by decide +kernel

private def box17503_13_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram661_run0.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_13_gram661_run8 : Option (Grid 11) := box17503_13_gram661_run8Rows.map Grid.ofRows
private theorem box17503_13_gram661_run8_eq : (box17503_13_gram661_run0.bind (run row17503Orientation.signs 1 0xa087)) = box17503_13_gram661_run8 := by decide +kernel

private theorem box17503_13_gram661_run : box17503_13_gram660_left.bind (run row17503Orientation.signs 9 0xa0879183708387a187a575a151a8918484a1) = box17503_13_gram661_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0879183708387a187a575a151a8918484a1 box17503_13_gram661_run0_eq (box17503_13_gram661_run8_eq)

private def box17503_13_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram661_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram661_left : Option (Grid 11) := box17503_13_gram661_leftRows.map Grid.ofRows
private theorem box17503_13_gram661_left_eq : splitChild? row17503Orientation.signs box17503_13_gram661_run8 0 0 1 8 (188213684013902) false = box17503_13_gram661_left := by decide +kernel

private def box17503_13_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram661_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram661_right : Option (Grid 11) := box17503_13_gram661_rightRows.map Grid.ofRows
private theorem box17503_13_gram661_right_eq : splitChild? row17503Orientation.signs box17503_13_gram661_run8 0 0 1 8 (188213684013902) true = box17503_13_gram661_right := by decide +kernel

private def box17503_13_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram661_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram662_run0 : Option (Grid 11) := box17503_13_gram662_run0Rows.map Grid.ofRows
private theorem box17503_13_gram662_run0_eq : (box17503_13_gram661_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_13_gram662_run0 := by decide +kernel

private def box17503_13_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram662_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a087))).map Grid.toRows)
private def box17503_13_gram662_run8 : Option (Grid 11) := box17503_13_gram662_run8Rows.map Grid.ofRows
private theorem box17503_13_gram662_run8_eq : (box17503_13_gram662_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a087)) = box17503_13_gram662_run8 := by decide +kernel

private def box17503_13_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram662_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a2517251))).map Grid.toRows)
private def box17503_13_gram662_run16 : Option (Grid 11) := box17503_13_gram662_run16Rows.map Grid.ofRows
private theorem box17503_13_gram662_run16_eq : (box17503_13_gram662_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a2517251)) = box17503_13_gram662_run16 := by decide +kernel

private def box17503_13_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram662_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183))).map Grid.toRows)
private def box17503_13_gram662_run24 : Option (Grid 11) := box17503_13_gram662_run24Rows.map Grid.ofRows
private theorem box17503_13_gram662_run24_eq : (box17503_13_gram662_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a19781a94182a092769183)) = box17503_13_gram662_run24 := by decide +kernel

private def box17503_13_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram662_run24.bind (run row17503Orientation.signs 7 0x5420421021a940989276a2857285))).map Grid.toRows)
private def box17503_13_gram662_run32 : Option (Grid 11) := box17503_13_gram662_run32Rows.map Grid.ofRows
private theorem box17503_13_gram662_run32_eq : (box17503_13_gram662_run24.bind (run row17503Orientation.signs 7 0x5420421021a940989276a2857285)) = box17503_13_gram662_run32 := by decide +kernel

private theorem box17503_13_gram662_run : box17503_13_gram661_left.bind (run row17503Orientation.signs 39 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_13_gram662_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031 box17503_13_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a087 box17503_13_gram662_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a2517251 box17503_13_gram662_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5420421021a940989276a2857285905292a140a19781a94182a092769183 box17503_13_gram662_run24_eq (box17503_13_gram662_run32_eq))))

def box17503_13_gram662 : Tree 11 := .close 39 0x5420421021a940989276a2857285905292a140a19781a94182a092769183954375a154a1978193814381a25172519031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_13_gram662_checked : box17503_13_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram661_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram662_run (by decide +kernel)

private def box17503_13_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram661_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a897a1a941918393819183938190319184918384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram663_run0 : Option (Grid 11) := box17503_13_gram663_run0Rows.map Grid.ofRows
private theorem box17503_13_gram663_run0_eq : (box17503_13_gram661_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a897a1a941918393819183938190319184918384a1a38193818031)) = box17503_13_gram663_run0 := by decide +kernel

private def box17503_13_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram663_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a897a1a941918393819183))).map Grid.toRows)
private def box17503_13_gram663_run8 : Option (Grid 11) := box17503_13_gram663_run8Rows.map Grid.ofRows
private theorem box17503_13_gram663_run8_eq : (box17503_13_gram663_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a897a1a941918393819183)) = box17503_13_gram663_run8 := by decide +kernel

private def box17503_13_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram663_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_13_gram663_run16 : Option (Grid 11) := box17503_13_gram663_run16Rows.map Grid.ofRows
private theorem box17503_13_gram663_run16_eq : (box17503_13_gram663_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_13_gram663_run16 := by decide +kernel

private theorem box17503_13_gram663_run : box17503_13_gram661_right.bind (run row17503Orientation.signs 17 0x93a8a941918393a897a1a941918393819183938190319184918384a1a38193818031) = box17503_13_gram663_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a941918393a897a1a941918393819183938190319184918384a1a38193818031 box17503_13_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a941918393a897a1a941918393819183 box17503_13_gram663_run8_eq (box17503_13_gram663_run16_eq))

private def box17503_13_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram663_run16 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram663_left : Option (Grid 11) := box17503_13_gram663_leftRows.map Grid.ofRows
private theorem box17503_13_gram663_left_eq : splitChild? row17503Orientation.signs box17503_13_gram663_run16 0 0 1 10 (95024492582794) false = box17503_13_gram663_left := by decide +kernel

private def box17503_13_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram663_run16 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram663_right : Option (Grid 11) := box17503_13_gram663_rightRows.map Grid.ofRows
private theorem box17503_13_gram663_right_eq : splitChild? row17503Orientation.signs box17503_13_gram663_run16 0 0 1 10 (95024492582794) true = box17503_13_gram663_right := by decide +kernel

private def box17503_13_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram663_left.bind (run row17503Orientation.signs 8 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8a0879184918387a175a184a1a081a941))).map Grid.toRows)
private def box17503_13_gram664_run0 : Option (Grid 11) := box17503_13_gram664_run0Rows.map Grid.ofRows
private theorem box17503_13_gram664_run0_eq : (box17503_13_gram663_left.bind (run row17503Orientation.signs 8 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8a0879184918387a175a184a1a081a941)) = box17503_13_gram664_run0 := by decide +kernel

private def box17503_13_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram664_run0.bind (run row17503Orientation.signs 8 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8))).map Grid.toRows)
private def box17503_13_gram664_run8 : Option (Grid 11) := box17503_13_gram664_run8Rows.map Grid.ofRows
private theorem box17503_13_gram664_run8_eq : (box17503_13_gram664_run0.bind (run row17503Orientation.signs 8 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8)) = box17503_13_gram664_run8 := by decide +kernel

private def box17503_13_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram664_run8.bind (run row17503Orientation.signs 8 0x4098905292a140a150a8a0879276954397a154a14381a251))).map Grid.toRows)
private def box17503_13_gram664_run16 : Option (Grid 11) := box17503_13_gram664_run16Rows.map Grid.ofRows
private theorem box17503_13_gram664_run16_eq : (box17503_13_gram664_run8.bind (run row17503Orientation.signs 8 0x4098905292a140a150a8a0879276954397a154a14381a251)) = box17503_13_gram664_run16 := by decide +kernel

private def box17503_13_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram664_run16.bind (run row17503Orientation.signs 4 0x4098905292a140a1))).map Grid.toRows)
private def box17503_13_gram664_run24 : Option (Grid 11) := box17503_13_gram664_run24Rows.map Grid.ofRows
private theorem box17503_13_gram664_run24_eq : (box17503_13_gram664_run16.bind (run row17503Orientation.signs 4 0x4098905292a140a1)) = box17503_13_gram664_run24 := by decide +kernel

private theorem box17503_13_gram664_run : box17503_13_gram663_left.bind (run row17503Orientation.signs 28 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8a0879184918387a175a184a1a081a941) = box17503_13_gram664_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8a0879184918387a175a184a1a081a941 box17503_13_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8 box17503_13_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098905292a140a150a8a0879276954397a154a14381a251 box17503_13_gram664_run16_eq (box17503_13_gram664_run24_eq)))

def box17503_13_gram664 : Tree 11 := .close 28 0x4098905292a140a150a8a0879276954397a154a14381a2517251a941215093a853a851a870a850a8a0879184918387a175a184a1a081a941
private theorem box17503_13_gram664_checked : box17503_13_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram663_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram664_run (by decide +kernel)

private def box17503_13_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram663_right.bind (run row17503Orientation.signs 8 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a941215053a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_13_gram665_run0 : Option (Grid 11) := box17503_13_gram665_run0Rows.map Grid.ofRows
private theorem box17503_13_gram665_run0_eq : (box17503_13_gram663_right.bind (run row17503Orientation.signs 8 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a941215053a851a850a89184918384a1a381a081)) = box17503_13_gram665_run0 := by decide +kernel

private def box17503_13_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram665_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a9412150))).map Grid.toRows)
private def box17503_13_gram665_run8 : Option (Grid 11) := box17503_13_gram665_run8Rows.map Grid.ofRows
private theorem box17503_13_gram665_run8_eq : (box17503_13_gram665_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a9412150)) = box17503_13_gram665_run8 := by decide +kernel

private def box17503_13_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram665_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a140a19276918395437251))).map Grid.toRows)
private def box17503_13_gram665_run16 : Option (Grid 11) := box17503_13_gram665_run16Rows.map Grid.ofRows
private theorem box17503_13_gram665_run16_eq : (box17503_13_gram665_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a140a19276918395437251)) = box17503_13_gram665_run16 := by decide +kernel

private def box17503_13_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram665_run16.bind (run row17503Orientation.signs 2 0x84304310))).map Grid.toRows)
private def box17503_13_gram665_run24 : Option (Grid 11) := box17503_13_gram665_run24Rows.map Grid.ofRows
private theorem box17503_13_gram665_run24_eq : (box17503_13_gram665_run16.bind (run row17503Orientation.signs 2 0x84304310)) = box17503_13_gram665_run24 := by decide +kernel

private theorem box17503_13_gram665_run : box17503_13_gram663_right.bind (run row17503Orientation.signs 26 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a941215053a851a850a89184918384a1a381a081) = box17503_13_gram665_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a941215053a851a850a89184918384a1a381a081 box17503_13_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a9412150 box17503_13_gram665_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x843043104098905292a140a19276918395437251 box17503_13_gram665_run16_eq (box17503_13_gram665_run24_eq)))

def box17503_13_gram665 : Tree 11 := .close 26 0x843043104098905292a140a1927691839543725197a893a875a154a14381a251a941215053a851a850a89184918384a1a381a081
private theorem box17503_13_gram665_checked : box17503_13_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram665_run (by decide +kernel)

def box17503_13_gram663 : Tree 11 := .split 17 0x93a8a941918393a897a1a941918393819183938190319184918384a1a38193818031 1 10 (95024492582794) box17503_13_gram664 box17503_13_gram665
private theorem box17503_13_gram663_checked : box17503_13_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram661_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram663_run box17503_13_gram663_left_eq box17503_13_gram663_right_eq box17503_13_gram664_checked box17503_13_gram665_checked

def box17503_13_gram661 : Tree 11 := .split 9 0xa0879183708387a187a575a151a8918484a1 1 8 (188213684013902) box17503_13_gram662 box17503_13_gram663
private theorem box17503_13_gram661_checked : box17503_13_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram660_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram661_run box17503_13_gram661_left_eq box17503_13_gram661_right_eq box17503_13_gram662_checked box17503_13_gram663_checked

private def box17503_13_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram660_right.bind (run row17503Orientation.signs 8 0xa0879183708387a1938195a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_13_gram666_run0 : Option (Grid 11) := box17503_13_gram666_run0Rows.map Grid.ofRows
private theorem box17503_13_gram666_run0_eq : (box17503_13_gram660_right.bind (run row17503Orientation.signs 8 0xa0879183708387a1938195a8918487a3918384a1a381)) = box17503_13_gram666_run0 := by decide +kernel

private def box17503_13_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram666_run0.bind (run row17503Orientation.signs 3 0xa08791837083))).map Grid.toRows)
private def box17503_13_gram666_run8 : Option (Grid 11) := box17503_13_gram666_run8Rows.map Grid.ofRows
private theorem box17503_13_gram666_run8_eq : (box17503_13_gram666_run0.bind (run row17503Orientation.signs 3 0xa08791837083)) = box17503_13_gram666_run8 := by decide +kernel

private theorem box17503_13_gram666_run : box17503_13_gram660_right.bind (run row17503Orientation.signs 11 0xa0879183708387a1938195a8918487a3918384a1a381) = box17503_13_gram666_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0879183708387a1938195a8918487a3918384a1a381 box17503_13_gram666_run0_eq (box17503_13_gram666_run8_eq)

private def box17503_13_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram666_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram666_left : Option (Grid 11) := box17503_13_gram666_leftRows.map Grid.ofRows
private theorem box17503_13_gram666_left_eq : splitChild? row17503Orientation.signs box17503_13_gram666_run8 0 0 1 8 (188213684013902) false = box17503_13_gram666_left := by decide +kernel

private def box17503_13_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram666_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram666_right : Option (Grid 11) := box17503_13_gram666_rightRows.map Grid.ofRows
private theorem box17503_13_gram666_right_eq : splitChild? row17503Orientation.signs box17503_13_gram666_run8 0 0 1 8 (188213684013902) true = box17503_13_gram666_right := by decide +kernel

private def box17503_13_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram666_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_13_gram667_run0 : Option (Grid 11) := box17503_13_gram667_run0Rows.map Grid.ofRows
private theorem box17503_13_gram667_run0_eq : (box17503_13_gram666_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031)) = box17503_13_gram667_run0 := by decide +kernel

private def box17503_13_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram667_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a0879184))).map Grid.toRows)
private def box17503_13_gram667_run8 : Option (Grid 11) := box17503_13_gram667_run8Rows.map Grid.ofRows
private theorem box17503_13_gram667_run8_eq : (box17503_13_gram667_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a0879184)) = box17503_13_gram667_run8 := by decide +kernel

private def box17503_13_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram667_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a941))).map Grid.toRows)
private def box17503_13_gram667_run16 : Option (Grid 11) := box17503_13_gram667_run16Rows.map Grid.ofRows
private theorem box17503_13_gram667_run16_eq : (box17503_13_gram667_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a941)) = box17503_13_gram667_run16 := by decide +kernel

private def box17503_13_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram667_run16.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a021303210))).map Grid.toRows)
private def box17503_13_gram667_run24 : Option (Grid 11) := box17503_13_gram667_run24Rows.map Grid.ofRows
private theorem box17503_13_gram667_run24_eq : (box17503_13_gram667_run16.bind (run row17503Orientation.signs 8 0x943242a1a29132914381932142a021303210)) = box17503_13_gram667_run24 := by decide +kernel

private def box17503_13_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram667_run24.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_13_gram667_run32 : Option (Grid 11) := box17503_13_gram667_run32Rows.map Grid.ofRows
private theorem box17503_13_gram667_run32_eq : (box17503_13_gram667_run24.bind (run row17503Orientation.signs 1 0x9432)) = box17503_13_gram667_run32 := by decide +kernel

private theorem box17503_13_gram667_run : box17503_13_gram666_left.bind (run row17503Orientation.signs 33 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031) = box17503_13_gram667_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031 box17503_13_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a0879184 box17503_13_gram667_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a941 box17503_13_gram667_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x943242a1a29132914381932142a021303210 box17503_13_gram667_run24_eq (box17503_13_gram667_run32_eq))))

def box17503_13_gram667 : Tree 11 := .close 33 0x943242a1a29132914381932142a02130321021a99276918497819381a2517251a94184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031
private theorem box17503_13_gram667_checked : box17503_13_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram666_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram667_run (by decide +kernel)

private def box17503_13_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram666_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram668_run0 : Option (Grid 11) := box17503_13_gram668_run0Rows.map Grid.ofRows
private theorem box17503_13_gram668_run0_eq : (box17503_13_gram666_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a850a89184918384a1a3819381a0818031)) = box17503_13_gram668_run0 := by decide +kernel

private def box17503_13_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram668_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a8))).map Grid.toRows)
private def box17503_13_gram668_run8 : Option (Grid 11) := box17503_13_gram668_run8Rows.map Grid.ofRows
private theorem box17503_13_gram668_run8_eq : (box17503_13_gram668_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a8)) = box17503_13_gram668_run8 := by decide +kernel

private def box17503_13_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram668_run8.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941))).map Grid.toRows)
private def box17503_13_gram668_run16 : Option (Grid 11) := box17503_13_gram668_run16Rows.map Grid.ofRows
private theorem box17503_13_gram668_run16_eq : (box17503_13_gram668_run8.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941)) = box17503_13_gram668_run16 := by decide +kernel

private theorem box17503_13_gram668_run : box17503_13_gram666_right.bind (run row17503Orientation.signs 24 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a850a89184918384a1a3819381a0818031) = box17503_13_gram668_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a850a89184918384a1a3819381a0818031 box17503_13_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a8 box17503_13_gram668_run8_eq (box17503_13_gram668_run16_eq))

private def box17503_13_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram668_run16 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram668_left : Option (Grid 11) := box17503_13_gram668_leftRows.map Grid.ofRows
private theorem box17503_13_gram668_left_eq : splitChild? row17503Orientation.signs box17503_13_gram668_run16 0 0 1 10 (95024492582794) false = box17503_13_gram668_left := by decide +kernel

private def box17503_13_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram668_run16 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram668_right : Option (Grid 11) := box17503_13_gram668_rightRows.map Grid.ofRows
private theorem box17503_13_gram668_right_eq : splitChild? row17503Orientation.signs box17503_13_gram668_run16 0 0 1 10 (95024492582794) true = box17503_13_gram668_right := by decide +kernel

private def box17503_13_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram668_left.bind (run row17503Orientation.signs 8 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387a087918487a175a184a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram669_run0 : Option (Grid 11) := box17503_13_gram669_run0Rows.map Grid.ofRows
private theorem box17503_13_gram669_run0_eq : (box17503_13_gram668_left.bind (run row17503Orientation.signs 8 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387a087918487a175a184a1a381a081a941)) = box17503_13_gram669_run0 := by decide +kernel

private def box17503_13_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram669_run0.bind (run row17503Orientation.signs 8 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387))).map Grid.toRows)
private def box17503_13_gram669_run8 : Option (Grid 11) := box17503_13_gram669_run8Rows.map Grid.ofRows
private theorem box17503_13_gram669_run8_eq : (box17503_13_gram669_run0.bind (run row17503Orientation.signs 8 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387)) = box17503_13_gram669_run8 := by decide +kernel

private def box17503_13_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram669_run8.bind (run row17503Orientation.signs 8 0x8490905295a192a140a1a941903150a8a08792769183a2517251))).map Grid.toRows)
private def box17503_13_gram669_run16 : Option (Grid 11) := box17503_13_gram669_run16Rows.map Grid.ofRows
private theorem box17503_13_gram669_run16_eq : (box17503_13_gram669_run8.bind (run row17503Orientation.signs 8 0x8490905295a192a140a1a941903150a8a08792769183a2517251)) = box17503_13_gram669_run16 := by decide +kernel

private def box17503_13_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram669_run16.bind (run row17503Orientation.signs 5 0x8490905295a192a140a1))).map Grid.toRows)
private def box17503_13_gram669_run24 : Option (Grid 11) := box17503_13_gram669_run24Rows.map Grid.ofRows
private theorem box17503_13_gram669_run24_eq : (box17503_13_gram669_run16.bind (run row17503Orientation.signs 5 0x8490905295a192a140a1)) = box17503_13_gram669_run24 := by decide +kernel

private theorem box17503_13_gram669_run : box17503_13_gram668_left.bind (run row17503Orientation.signs 29 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387a087918487a175a184a1a381a081a941) = box17503_13_gram669_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387a087918487a175a184a1a381a081a941 box17503_13_gram669_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387 box17503_13_gram669_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8490905295a192a140a1a941903150a8a08792769183a2517251 box17503_13_gram669_run16_eq (box17503_13_gram669_run24_eq)))

def box17503_13_gram669 : Tree 11 := .close 29 0x8490905295a192a140a1a941903150a8a08792769183a25172517031215097a893a871a851a850a8a387a087918487a175a184a1a381a081a941
private theorem box17503_13_gram669_checked : box17503_13_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram669_run (by decide +kernel)

private def box17503_13_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram668_right.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a851a843989184918384a1a381a371a941))).map Grid.toRows)
private def box17503_13_gram670_run0 : Option (Grid 11) := box17503_13_gram670_run0Rows.map Grid.ofRows
private theorem box17503_13_gram670_run0_eq : (box17503_13_gram668_right.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a851a843989184918384a1a381a371a941)) = box17503_13_gram670_run0 := by decide +kernel

private def box17503_13_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run0.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a8))).map Grid.toRows)
private def box17503_13_gram670_run8 : Option (Grid 11) := box17503_13_gram670_run8Rows.map Grid.ofRows
private theorem box17503_13_gram670_run8_eq : (box17503_13_gram670_run0.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a8)) = box17503_13_gram670_run8 := by decide +kernel

private def box17503_13_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run8.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8))).map Grid.toRows)
private def box17503_13_gram670_run16 : Option (Grid 11) := box17503_13_gram670_run16Rows.map Grid.ofRows
private theorem box17503_13_gram670_run16_eq : (box17503_13_gram670_run8.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8)) = box17503_13_gram670_run16 := by decide +kernel

private def box17503_13_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run16.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a9412130))).map Grid.toRows)
private def box17503_13_gram670_run24 : Option (Grid 11) := box17503_13_gram670_run24Rows.map Grid.ofRows
private theorem box17503_13_gram670_run24_eq : (box17503_13_gram670_run16.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a9412130)) = box17503_13_gram670_run24 := by decide +kernel

private def box17503_13_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run24.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a8))).map Grid.toRows)
private def box17503_13_gram670_run32 : Option (Grid 11) := box17503_13_gram670_run32Rows.map Grid.ofRows
private theorem box17503_13_gram670_run32_eq : (box17503_13_gram670_run24.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a8)) = box17503_13_gram670_run32 := by decide +kernel

private def box17503_13_gram670_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run32.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1))).map Grid.toRows)
private def box17503_13_gram670_run40 : Option (Grid 11) := box17503_13_gram670_run40Rows.map Grid.ofRows
private theorem box17503_13_gram670_run40_eq : (box17503_13_gram670_run32.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1)) = box17503_13_gram670_run40 := by decide +kernel

private def box17503_13_gram670_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run40.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a8))).map Grid.toRows)
private def box17503_13_gram670_run48 : Option (Grid 11) := box17503_13_gram670_run48Rows.map Grid.ofRows
private theorem box17503_13_gram670_run48_eq : (box17503_13_gram670_run40.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a8)) = box17503_13_gram670_run48 := by decide +kernel

private def box17503_13_gram670_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run48.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1))).map Grid.toRows)
private def box17503_13_gram670_run56 : Option (Grid 11) := box17503_13_gram670_run56Rows.map Grid.ofRows
private theorem box17503_13_gram670_run56_eq : (box17503_13_gram670_run48.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1)) = box17503_13_gram670_run56 := by decide +kernel

private def box17503_13_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run56.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a8))).map Grid.toRows)
private def box17503_13_gram670_run64 : Option (Grid 11) := box17503_13_gram670_run64Rows.map Grid.ofRows
private theorem box17503_13_gram670_run64_eq : (box17503_13_gram670_run56.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a8)) = box17503_13_gram670_run64 := by decide +kernel

private def box17503_13_gram670_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run64.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183))).map Grid.toRows)
private def box17503_13_gram670_run72 : Option (Grid 11) := box17503_13_gram670_run72Rows.map Grid.ofRows
private theorem box17503_13_gram670_run72_eq : (box17503_13_gram670_run64.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183)) = box17503_13_gram670_run72 := by decide +kernel

private def box17503_13_gram670_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run72.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270))).map Grid.toRows)
private def box17503_13_gram670_run80 : Option (Grid 11) := box17503_13_gram670_run80Rows.map Grid.ofRows
private theorem box17503_13_gram670_run80_eq : (box17503_13_gram670_run72.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270)) = box17503_13_gram670_run80 := by decide +kernel

private def box17503_13_gram670_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run80.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183))).map Grid.toRows)
private def box17503_13_gram670_run88 : Option (Grid 11) := box17503_13_gram670_run88Rows.map Grid.ofRows
private theorem box17503_13_gram670_run88_eq : (box17503_13_gram670_run80.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183)) = box17503_13_gram670_run88 := by decide +kernel

private def box17503_13_gram670_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run88.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290))).map Grid.toRows)
private def box17503_13_gram670_run96 : Option (Grid 11) := box17503_13_gram670_run96Rows.map Grid.ofRows
private theorem box17503_13_gram670_run96_eq : (box17503_13_gram670_run88.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290)) = box17503_13_gram670_run96 := by decide +kernel

private def box17503_13_gram670_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run96.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a6979276))).map Grid.toRows)
private def box17503_13_gram670_run104 : Option (Grid 11) := box17503_13_gram670_run104Rows.map Grid.ofRows
private theorem box17503_13_gram670_run104_eq : (box17503_13_gram670_run96.bind (run row17503Orientation.signs 8 0x4098906292a140a1a251a290213060a9a6979276)) = box17503_13_gram670_run104 := by decide +kernel

private def box17503_13_gram670_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram670_run104.bind (run row17503Orientation.signs 2 0x40989062))).map Grid.toRows)
private def box17503_13_gram670_run112 : Option (Grid 11) := box17503_13_gram670_run112Rows.map Grid.ofRows
private theorem box17503_13_gram670_run112_eq : (box17503_13_gram670_run104.bind (run row17503Orientation.signs 2 0x40989062)) = box17503_13_gram670_run112 := by decide +kernel

private theorem box17503_13_gram670_run : box17503_13_gram668_right.bind (run row17503Orientation.signs 114 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a851a843989184918384a1a381a371a941) = box17503_13_gram670_run112 :=
  run_from_eq row17503Orientation.signs 8 106 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a851a843989184918384a1a381a371a941 box17503_13_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 98 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a8 box17503_13_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 90 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8 box17503_13_gram670_run16_eq (run_from_eq row17503Orientation.signs 8 82 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a9412130 box17503_13_gram670_run24_eq (run_from_eq row17503Orientation.signs 8 74 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a8 box17503_13_gram670_run32_eq (run_from_eq row17503Orientation.signs 8 66 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1 box17503_13_gram670_run40_eq (run_from_eq row17503Orientation.signs 8 58 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a8 box17503_13_gram670_run48_eq (run_from_eq row17503Orientation.signs 8 50 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1 box17503_13_gram670_run56_eq (run_from_eq row17503Orientation.signs 8 42 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a8 box17503_13_gram670_run64_eq (run_from_eq row17503Orientation.signs 8 34 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183 box17503_13_gram670_run72_eq (run_from_eq row17503Orientation.signs 8 26 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270 box17503_13_gram670_run80_eq (run_from_eq row17503Orientation.signs 8 18 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183 box17503_13_gram670_run88_eq (run_from_eq row17503Orientation.signs 8 10 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290 box17503_13_gram670_run96_eq (run_from_eq row17503Orientation.signs 8 2 0x4098906292a140a1a251a290213060a9a6979276 box17503_13_gram670_run104_eq (box17503_13_gram670_run112_eq))))))))))))))

def box17503_13_gram670 : Tree 11 := .close 114 0x4098906292a140a1a251a290213060a9a697927691a46072906292a1a2517251a941a290a9803270213097a87296927690769183607292a1a2517251a941a290a9803270213097a893a891a87296927690769183607292a1a941a290a980327097a893a891a890a87296927690769183607292a1a2517251a941a290213097a893a891a890a872969276907632549183607292a1a25172514251a941213097a893a891a872963254918392a1a2514251a941213097a893a8325491834251a941903193a8918375a154a14381a941215093a853a851a843989184918384a1a381a371a941
private theorem box17503_13_gram670_checked : box17503_13_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram668_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram670_run (by decide +kernel)

def box17503_13_gram668 : Tree 11 := .split 24 0x93a8a941918393a8a941918393a8a941a380a08791839781938171a851a870a850a89184918384a1a3819381a0818031 1 10 (95024492582794) box17503_13_gram669 box17503_13_gram670
private theorem box17503_13_gram668_checked : box17503_13_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram666_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram668_run box17503_13_gram668_left_eq box17503_13_gram668_right_eq box17503_13_gram669_checked box17503_13_gram670_checked

def box17503_13_gram666 : Tree 11 := .split 11 0xa0879183708387a1938195a8918487a3918384a1a381 1 8 (188213684013902) box17503_13_gram667 box17503_13_gram668
private theorem box17503_13_gram666_checked : box17503_13_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram660_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram666_run box17503_13_gram666_left_eq box17503_13_gram666_right_eq box17503_13_gram667_checked box17503_13_gram668_checked

def box17503_13_gram660 : Tree 11 := .split 1 0x51a4 8 10 (-39324364909653) box17503_13_gram661 box17503_13_gram666
private theorem box17503_13_gram660_checked : box17503_13_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram654_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram660_run box17503_13_gram660_left_eq box17503_13_gram660_right_eq box17503_13_gram661_checked box17503_13_gram666_checked

def box17503_13_gram654 : Tree 11 := .split 1 0x8431 1 10 (88835589508000) box17503_13_gram655 box17503_13_gram660
private theorem box17503_13_gram654_checked : box17503_13_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram652_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram654_run box17503_13_gram654_left_eq box17503_13_gram654_right_eq box17503_13_gram655_checked box17503_13_gram660_checked

def box17503_13_gram652 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram653 box17503_13_gram654
private theorem box17503_13_gram652_checked : box17503_13_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram648_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram652_run box17503_13_gram652_left_eq box17503_13_gram652_right_eq box17503_13_gram653_checked box17503_13_gram654_checked

def box17503_13_gram648 : Tree 11 := .split 0 0x0 1 10 (76457783358413) box17503_13_gram649 box17503_13_gram652
theorem box17503_13_gram648_checked : box17503_13_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram647_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram648_run box17503_13_gram648_left_eq box17503_13_gram648_right_eq box17503_13_gram649_checked box17503_13_gram652_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
