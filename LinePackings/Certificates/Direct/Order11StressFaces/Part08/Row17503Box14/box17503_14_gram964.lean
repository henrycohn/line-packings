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
private def box17503_14_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram930_right.bind (run row17503Orientation.signs 4 0x91a891a4718387a1))).map Grid.toRows)
private def box17503_14_gram964_run0 : Option (Grid 11) := box17503_14_gram964_run0Rows.map Grid.ofRows
private theorem box17503_14_gram964_run0_eq : (box17503_14_gram930_right.bind (run row17503Orientation.signs 4 0x91a891a4718387a1)) = box17503_14_gram964_run0 := by decide +kernel

private theorem box17503_14_gram964_run : box17503_14_gram930_right.bind (run row17503Orientation.signs 4 0x91a891a4718387a1) = box17503_14_gram964_run0 :=
  box17503_14_gram964_run0_eq

private def box17503_14_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram964_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram964_left : Option (Grid 11) := box17503_14_gram964_leftRows.map Grid.ofRows
private theorem box17503_14_gram964_left_eq : splitChild? row17503Orientation.signs box17503_14_gram964_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram964_left := by decide +kernel

private def box17503_14_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram964_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram964_right : Option (Grid 11) := box17503_14_gram964_rightRows.map Grid.ofRows
private theorem box17503_14_gram964_right_eq : splitChild? row17503Orientation.signs box17503_14_gram964_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram964_right := by decide +kernel

private def box17503_14_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram964_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram965_run0 : Option (Grid 11) := box17503_14_gram965_run0Rows.map Grid.ofRows
private theorem box17503_14_gram965_run0_eq : (box17503_14_gram964_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram965_run0 := by decide +kernel

private theorem box17503_14_gram965_run : box17503_14_gram964_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram965_run0 :=
  box17503_14_gram965_run0_eq

def box17503_14_gram965 : Tree 11 := .close 1 0x91a8
private theorem box17503_14_gram965_checked : box17503_14_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram964_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram965_run (by decide +kernel)

private def box17503_14_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram964_right.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_14_gram966_run0 : Option (Grid 11) := box17503_14_gram966_run0Rows.map Grid.ofRows
private theorem box17503_14_gram966_run0_eq : (box17503_14_gram964_right.bind (run row17503Orientation.signs 1 0x9031)) = box17503_14_gram966_run0 := by decide +kernel

private theorem box17503_14_gram966_run : box17503_14_gram964_right.bind (run row17503Orientation.signs 1 0x9031) = box17503_14_gram966_run0 :=
  box17503_14_gram966_run0_eq

private def box17503_14_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram966_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram966_left : Option (Grid 11) := box17503_14_gram966_leftRows.map Grid.ofRows
private theorem box17503_14_gram966_left_eq : splitChild? row17503Orientation.signs box17503_14_gram966_run0 0 0 1 8 (128795131357800) false = box17503_14_gram966_left := by decide +kernel

private def box17503_14_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram966_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram966_right : Option (Grid 11) := box17503_14_gram966_rightRows.map Grid.ofRows
private theorem box17503_14_gram966_right_eq : splitChild? row17503Orientation.signs box17503_14_gram966_run0 0 0 1 8 (128795131357800) true = box17503_14_gram966_right := by decide +kernel

private def box17503_14_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram966_left.bind (run row17503Orientation.signs 5 0xa098a081908140818031))).map Grid.toRows)
private def box17503_14_gram967_run0 : Option (Grid 11) := box17503_14_gram967_run0Rows.map Grid.ofRows
private theorem box17503_14_gram967_run0_eq : (box17503_14_gram966_left.bind (run row17503Orientation.signs 5 0xa098a081908140818031)) = box17503_14_gram967_run0 := by decide +kernel

private theorem box17503_14_gram967_run : box17503_14_gram966_left.bind (run row17503Orientation.signs 5 0xa098a081908140818031) = box17503_14_gram967_run0 :=
  box17503_14_gram967_run0_eq

private def box17503_14_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram967_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram967_left : Option (Grid 11) := box17503_14_gram967_leftRows.map Grid.ofRows
private theorem box17503_14_gram967_left_eq : splitChild? row17503Orientation.signs box17503_14_gram967_run0 0 0 1 10 (139024183135517) false = box17503_14_gram967_left := by decide +kernel

private def box17503_14_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram967_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram967_right : Option (Grid 11) := box17503_14_gram967_rightRows.map Grid.ofRows
private theorem box17503_14_gram967_right_eq : splitChild? row17503Orientation.signs box17503_14_gram967_run0 0 0 1 10 (139024183135517) true = box17503_14_gram967_right := by decide +kernel

private def box17503_14_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram967_left.bind (run row17503Orientation.signs 5 0x619464a961a984a1a941))).map Grid.toRows)
private def box17503_14_gram968_run0 : Option (Grid 11) := box17503_14_gram968_run0Rows.map Grid.ofRows
private theorem box17503_14_gram968_run0_eq : (box17503_14_gram967_left.bind (run row17503Orientation.signs 5 0x619464a961a984a1a941)) = box17503_14_gram968_run0 := by decide +kernel

private theorem box17503_14_gram968_run : box17503_14_gram967_left.bind (run row17503Orientation.signs 5 0x619464a961a984a1a941) = box17503_14_gram968_run0 :=
  box17503_14_gram968_run0_eq

private def box17503_14_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram968_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram968_left : Option (Grid 11) := box17503_14_gram968_leftRows.map Grid.ofRows
private theorem box17503_14_gram968_left_eq : splitChild? row17503Orientation.signs box17503_14_gram968_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram968_left := by decide +kernel

private def box17503_14_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram968_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram968_right : Option (Grid 11) := box17503_14_gram968_rightRows.map Grid.ofRows
private theorem box17503_14_gram968_right_eq : splitChild? row17503Orientation.signs box17503_14_gram968_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram968_right := by decide +kernel

private def box17503_14_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram968_left.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a890a850a8a098718387a1a381a081a980))).map Grid.toRows)
private def box17503_14_gram969_run0 : Option (Grid 11) := box17503_14_gram969_run0Rows.map Grid.ofRows
private theorem box17503_14_gram969_run0_eq : (box17503_14_gram968_left.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a890a850a8a098718387a1a381a081a980)) = box17503_14_gram969_run0 := by decide +kernel

private def box17503_14_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram969_run0.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram969_run8 : Option (Grid 11) := box17503_14_gram969_run8Rows.map Grid.ofRows
private theorem box17503_14_gram969_run8_eq : (box17503_14_gram969_run0.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a8)) = box17503_14_gram969_run8 := by decide +kernel

private def box17503_14_gram969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram969_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618051986194608495a36052938186716571))).map Grid.toRows)
private def box17503_14_gram969_run16 : Option (Grid 11) := box17503_14_gram969_run16Rows.map Grid.ofRows
private theorem box17503_14_gram969_run16_eq : (box17503_14_gram969_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618051986194608495a36052938186716571)) = box17503_14_gram969_run16 := by decide +kernel

private def box17503_14_gram969_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram969_run16.bind (run row17503Orientation.signs 6 0x605265a16081a67186906180))).map Grid.toRows)
private def box17503_14_gram969_run24 : Option (Grid 11) := box17503_14_gram969_run24Rows.map Grid.ofRows
private theorem box17503_14_gram969_run24_eq : (box17503_14_gram969_run16.bind (run row17503Orientation.signs 6 0x605265a16081a67186906180)) = box17503_14_gram969_run24 := by decide +kernel

private theorem box17503_14_gram969_run : box17503_14_gram968_left.bind (run row17503Orientation.signs 30 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a890a850a8a098718387a1a381a081a980) = box17503_14_gram969_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a890a850a8a098718387a1a381a081a980 box17503_14_gram969_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a8 box17503_14_gram969_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x605265a16081a6718690618051986194608495a36052938186716571 box17503_14_gram969_run16_eq (box17503_14_gram969_run24_eq)))

def box17503_14_gram969 : Tree 11 := .close 30 0x605265a16081a6718690618051986194608495a36052938186716571a37164a961a995a875a853a891a851a890a850a8a098718387a1a381a081a980
private theorem box17503_14_gram969_checked : box17503_14_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram968_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram969_run (by decide +kernel)

private def box17503_14_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram968_right.bind (run row17503Orientation.signs 5 0xa385605295a853a850a8))).map Grid.toRows)
private def box17503_14_gram970_run0 : Option (Grid 11) := box17503_14_gram970_run0Rows.map Grid.ofRows
private theorem box17503_14_gram970_run0_eq : (box17503_14_gram968_right.bind (run row17503Orientation.signs 5 0xa385605295a853a850a8)) = box17503_14_gram970_run0 := by decide +kernel

private theorem box17503_14_gram970_run : box17503_14_gram968_right.bind (run row17503Orientation.signs 5 0xa385605295a853a850a8) = box17503_14_gram970_run0 :=
  box17503_14_gram970_run0_eq

private def box17503_14_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram970_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram970_left : Option (Grid 11) := box17503_14_gram970_leftRows.map Grid.ofRows
private theorem box17503_14_gram970_left_eq : splitChild? row17503Orientation.signs box17503_14_gram970_run0 0 0 1 8 (116816701597386) false = box17503_14_gram970_left := by decide +kernel

private def box17503_14_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram970_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram970_right : Option (Grid 11) := box17503_14_gram970_rightRows.map Grid.ofRows
private theorem box17503_14_gram970_right_eq : splitChild? row17503Orientation.signs box17503_14_gram970_run0 0 0 1 8 (116816701597386) true = box17503_14_gram970_right := by decide +kernel

private def box17503_14_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram970_left.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a384a1a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_14_gram971_run0 : Option (Grid 11) := box17503_14_gram971_run0Rows.map Grid.ofRows
private theorem box17503_14_gram971_run0_eq : (box17503_14_gram970_left.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a384a1a3819381a0819081408186718031)) = box17503_14_gram971_run0 := by decide +kernel

private def box17503_14_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram971_run0.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a3))).map Grid.toRows)
private def box17503_14_gram971_run8 : Option (Grid 11) := box17503_14_gram971_run8Rows.map Grid.ofRows
private theorem box17503_14_gram971_run8_eq : (box17503_14_gram971_run0.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a3)) = box17503_14_gram971_run8 := by decide +kernel

private def box17503_14_gram971_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram971_run8.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a08490))).map Grid.toRows)
private def box17503_14_gram971_run16 : Option (Grid 11) := box17503_14_gram971_run16Rows.map Grid.ofRows
private theorem box17503_14_gram971_run16_eq : (box17503_14_gram971_run8.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a08490)) = box17503_14_gram971_run16 := by decide +kernel

private def box17503_14_gram971_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram971_run16.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a561946094))).map Grid.toRows)
private def box17503_14_gram971_run24 : Option (Grid 11) := box17503_14_gram971_run24Rows.map Grid.ofRows
private theorem box17503_14_gram971_run24_eq : (box17503_14_gram971_run16.bind (run row17503Orientation.signs 8 0x964292818261862164906480428061802180824084206120429682a561946094)) = box17503_14_gram971_run24 := by decide +kernel

private def box17503_14_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram971_run24.bind (run row17503Orientation.signs 8 0x96429281826186216490648042806180))).map Grid.toRows)
private def box17503_14_gram971_run32 : Option (Grid 11) := box17503_14_gram971_run32Rows.map Grid.ofRows
private theorem box17503_14_gram971_run32_eq : (box17503_14_gram971_run24.bind (run row17503Orientation.signs 8 0x96429281826186216490648042806180)) = box17503_14_gram971_run32 := by decide +kernel

private theorem box17503_14_gram971_run : box17503_14_gram970_left.bind (run row17503Orientation.signs 40 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a384a1a3819381a0819081408186718031) = box17503_14_gram971_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a384a1a3819381a0819081408186718031 box17503_14_gram971_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a3 box17503_14_gram971_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a08490 box17503_14_gram971_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x964292818261862164906480428061802180824084206120429682a561946094 box17503_14_gram971_run24_eq (box17503_14_gram971_run32_eq))))

def box17503_14_gram971 : Tree 11 := .close 40 0x964292818261862164906480428061802180824084206120429682a5619460949062605292a142a14081a25142a084906480218051a850a85198a098608495a384a1a3819381a0819081408186718031
private theorem box17503_14_gram971_checked : box17503_14_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram970_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram971_run (by decide +kernel)

private def box17503_14_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram970_right.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1a981a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_14_gram972_run0 : Option (Grid 11) := box17503_14_gram972_run0Rows.map Grid.ofRows
private theorem box17503_14_gram972_run0_eq : (box17503_14_gram970_right.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1a981a3819381a0819081408186718031)) = box17503_14_gram972_run0 := by decide +kernel

private def box17503_14_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram972_run0.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1))).map Grid.toRows)
private def box17503_14_gram972_run8 : Option (Grid 11) := box17503_14_gram972_run8Rows.map Grid.ofRows
private theorem box17503_14_gram972_run8_eq : (box17503_14_gram972_run0.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1)) = box17503_14_gram972_run8 := by decide +kernel

private def box17503_14_gram972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram972_run8.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram972_run16 : Option (Grid 11) := box17503_14_gram972_run16Rows.map Grid.ofRows
private theorem box17503_14_gram972_run16_eq : (box17503_14_gram972_run8.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a8)) = box17503_14_gram972_run16 := by decide +kernel

private def box17503_14_gram972_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram972_run16.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a941))).map Grid.toRows)
private def box17503_14_gram972_run24 : Option (Grid 11) := box17503_14_gram972_run24Rows.map Grid.ofRows
private theorem box17503_14_gram972_run24_eq : (box17503_14_gram972_run16.bind (run row17503Orientation.signs 8 0xa251218082305120a210321050982176619495a390626152605292a165717251a941)) = box17503_14_gram972_run24 := by decide +kernel

private def box17503_14_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram972_run24.bind (run row17503Orientation.signs 8 0xa251218082305120a2103210509821766194))).map Grid.toRows)
private def box17503_14_gram972_run32 : Option (Grid 11) := box17503_14_gram972_run32Rows.map Grid.ofRows
private theorem box17503_14_gram972_run32_eq : (box17503_14_gram972_run24.bind (run row17503Orientation.signs 8 0xa251218082305120a2103210509821766194)) = box17503_14_gram972_run32 := by decide +kernel

private def box17503_14_gram972_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram972_run32.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram972_run40 : Option (Grid 11) := box17503_14_gram972_run40Rows.map Grid.ofRows
private theorem box17503_14_gram972_run40_eq : (box17503_14_gram972_run32.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram972_run40 := by decide +kernel

private theorem box17503_14_gram972_run : box17503_14_gram970_right.bind (run row17503Orientation.signs 41 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1a981a3819381a0819081408186718031) = box17503_14_gram972_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1a981a3819381a0819081408186718031 box17503_14_gram972_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1 box17503_14_gram972_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a8 box17503_14_gram972_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa251218082305120a210321050982176619495a390626152605292a165717251a941 box17503_14_gram972_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa251218082305120a2103210509821766194 box17503_14_gram972_run32_eq (box17503_14_gram972_run40_eq)))))

def box17503_14_gram972 : Tree 11 := .close 41 0xa251218082305120a210321050982176619495a390626152605292a165717251a94164802180215061a975a853a891a851a850a85198a098608495a3718387a184a1a981a3819381a0819081408186718031
private theorem box17503_14_gram972_checked : box17503_14_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram972_run (by decide +kernel)

def box17503_14_gram970 : Tree 11 := .split 5 0xa385605295a853a850a8 1 8 (116816701597386) box17503_14_gram971 box17503_14_gram972
private theorem box17503_14_gram970_checked : box17503_14_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram968_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram970_run box17503_14_gram970_left_eq box17503_14_gram970_right_eq box17503_14_gram971_checked box17503_14_gram972_checked

def box17503_14_gram968 : Tree 11 := .split 5 0x619464a961a984a1a941 8 10 (-163680793849423) box17503_14_gram969 box17503_14_gram970
private theorem box17503_14_gram968_checked : box17503_14_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram967_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram968_run box17503_14_gram968_left_eq box17503_14_gram968_right_eq box17503_14_gram969_checked box17503_14_gram970_checked

private def box17503_14_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram967_right.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a891a451a4718387a184a1a081a371a941))).map Grid.toRows)
private def box17503_14_gram973_run0 : Option (Grid 11) := box17503_14_gram973_run0Rows.map Grid.ofRows
private theorem box17503_14_gram973_run0_eq : (box17503_14_gram967_right.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a891a451a4718387a184a1a081a371a941)) = box17503_14_gram973_run0 := by decide +kernel

private def box17503_14_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram973_run0.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a8))).map Grid.toRows)
private def box17503_14_gram973_run8 : Option (Grid 11) := box17503_14_gram973_run8Rows.map Grid.ofRows
private theorem box17503_14_gram973_run8_eq : (box17503_14_gram973_run0.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a8)) = box17503_14_gram973_run8 := by decide +kernel

private def box17503_14_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram973_run8.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081))).map Grid.toRows)
private def box17503_14_gram973_run16 : Option (Grid 11) := box17503_14_gram973_run16Rows.map Grid.ofRows
private theorem box17503_14_gram973_run16_eq : (box17503_14_gram973_run8.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081)) = box17503_14_gram973_run16 := by decide +kernel

private def box17503_14_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram973_run16.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194))).map Grid.toRows)
private def box17503_14_gram973_run24 : Option (Grid 11) := box17503_14_gram973_run24Rows.map Grid.ofRows
private theorem box17503_14_gram973_run24_eq : (box17503_14_gram973_run16.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194)) = box17503_14_gram973_run24 := by decide +kernel

private def box17503_14_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram973_run24.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a18671))).map Grid.toRows)
private def box17503_14_gram973_run32 : Option (Grid 11) := box17503_14_gram973_run32Rows.map Grid.ofRows
private theorem box17503_14_gram973_run32_eq : (box17503_14_gram973_run24.bind (run row17503Orientation.signs 8 0x60526081657186216180218082404296619460845084605240a18671)) = box17503_14_gram973_run32 := by decide +kernel

private def box17503_14_gram973_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram973_run32.bind (run row17503Orientation.signs 6 0x605260816571862161802180))).map Grid.toRows)
private def box17503_14_gram973_run40 : Option (Grid 11) := box17503_14_gram973_run40Rows.map Grid.ofRows
private theorem box17503_14_gram973_run40_eq : (box17503_14_gram973_run32.bind (run row17503Orientation.signs 6 0x605260816571862161802180)) = box17503_14_gram973_run40 := by decide +kernel

private theorem box17503_14_gram973_run : box17503_14_gram967_right.bind (run row17503Orientation.signs 46 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a891a451a4718387a184a1a081a371a941) = box17503_14_gram973_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a891a451a4718387a184a1a081a371a941 box17503_14_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a8 box17503_14_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081 box17503_14_gram973_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194 box17503_14_gram973_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x60526081657186216180218082404296619460845084605240a18671 box17503_14_gram973_run32_eq (box17503_14_gram973_run40_eq)))))

def box17503_14_gram973 : Tree 11 := .close 46 0x60526081657186216180218082404296619460845084605240a1867192a042a021a064a961a95198a0986194508495a354a354a192a1938143819081a371a941903164a975a893a853a891a891a451a4718387a184a1a081a371a941
private theorem box17503_14_gram973_checked : box17503_14_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram967_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram973_run (by decide +kernel)

def box17503_14_gram967 : Tree 11 := .split 5 0xa098a081908140818031 1 10 (139024183135517) box17503_14_gram968 box17503_14_gram973
private theorem box17503_14_gram967_checked : box17503_14_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram966_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram967_run box17503_14_gram967_left_eq box17503_14_gram967_right_eq box17503_14_gram968_checked box17503_14_gram973_checked

private def box17503_14_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram966_right.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a975a893a853a891a887a1a981a3819381))).map Grid.toRows)
private def box17503_14_gram974_run0 : Option (Grid 11) := box17503_14_gram974_run0Rows.map Grid.ofRows
private theorem box17503_14_gram974_run0_eq : (box17503_14_gram966_right.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a975a893a853a891a887a1a981a3819381)) = box17503_14_gram974_run0 := by decide +kernel

private def box17503_14_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram974_run0.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a9))).map Grid.toRows)
private def box17503_14_gram974_run8 : Option (Grid 11) := box17503_14_gram974_run8Rows.map Grid.ofRows
private theorem box17503_14_gram974_run8_eq : (box17503_14_gram974_run0.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a9)) = box17503_14_gram974_run8 := by decide +kernel

private def box17503_14_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram974_run8.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a391))).map Grid.toRows)
private def box17503_14_gram974_run16 : Option (Grid 11) := box17503_14_gram974_run16Rows.map Grid.ofRows
private theorem box17503_14_gram974_run16_eq : (box17503_14_gram974_run8.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a391)) = box17503_14_gram974_run16 := by decide +kernel

private def box17503_14_gram974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram974_run16.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194))).map Grid.toRows)
private def box17503_14_gram974_run24 : Option (Grid 11) := box17503_14_gram974_run24Rows.map Grid.ofRows
private theorem box17503_14_gram974_run24_eq : (box17503_14_gram974_run16.bind (run row17503Orientation.signs 8 0x9062605260818671657192717261903121a081a95198a098a1946194)) = box17503_14_gram974_run24 := by decide +kernel

private def box17503_14_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram974_run24.bind (run row17503Orientation.signs 6 0x906260526081867165719271))).map Grid.toRows)
private def box17503_14_gram974_run32 : Option (Grid 11) := box17503_14_gram974_run32Rows.map Grid.ofRows
private theorem box17503_14_gram974_run32_eq : (box17503_14_gram974_run24.bind (run row17503Orientation.signs 6 0x906260526081867165719271)) = box17503_14_gram974_run32 := by decide +kernel

private theorem box17503_14_gram974_run : box17503_14_gram966_right.bind (run row17503Orientation.signs 38 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a975a893a853a891a887a1a981a3819381) = box17503_14_gram974_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a975a893a853a891a887a1a981a3819381 box17503_14_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a9 box17503_14_gram974_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a391 box17503_14_gram974_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9062605260818671657192717261903121a081a95198a098a1946194 box17503_14_gram974_run24_eq (box17503_14_gram974_run32_eq))))

def box17503_14_gram974 : Tree 11 := .close 38 0x9062605260818671657192717261903121a081a95198a098a1946194508495a354a3718397a140a18491a39143919381a081a9419031803164a961a975a893a853a891a887a1a981a3819381
private theorem box17503_14_gram974_checked : box17503_14_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram966_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram974_run (by decide +kernel)

def box17503_14_gram966 : Tree 11 := .split 1 0x9031 1 8 (128795131357800) box17503_14_gram967 box17503_14_gram974
private theorem box17503_14_gram966_checked : box17503_14_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram964_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram966_run box17503_14_gram966_left_eq box17503_14_gram966_right_eq box17503_14_gram967_checked box17503_14_gram974_checked

def box17503_14_gram964 : Tree 11 := .split 4 0x91a891a4718387a1 8 10 (-176009099206376) box17503_14_gram965 box17503_14_gram966
theorem box17503_14_gram964_checked : box17503_14_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram930_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram964_run box17503_14_gram964_left_eq box17503_14_gram964_right_eq box17503_14_gram965_checked box17503_14_gram966_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
