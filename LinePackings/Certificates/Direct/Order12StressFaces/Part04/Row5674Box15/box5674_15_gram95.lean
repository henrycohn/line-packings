module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

/-! # Gram checks for row 5674 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram39_right.bind (run row5674Orientation.signs 8 0x3210603221303210213032105062603293212130321021303296))).map Grid.toRows)
private def box5674_15_gram95_run0 : Option (Grid 12) := box5674_15_gram95_run0Rows.map Grid.ofRows
private theorem box5674_15_gram95_run0_eq : (box5674_15_gram39_right.bind (run row5674Orientation.signs 8 0x3210603221303210213032105062603293212130321021303296)) = box5674_15_gram95_run0 := by decide +kernel

private def box5674_15_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram95_run0.bind (run row5674Orientation.signs 5 0x32106032213032102130))).map Grid.toRows)
private def box5674_15_gram95_run8 : Option (Grid 12) := box5674_15_gram95_run8Rows.map Grid.ofRows
private theorem box5674_15_gram95_run8_eq : (box5674_15_gram95_run0.bind (run row5674Orientation.signs 5 0x32106032213032102130)) = box5674_15_gram95_run8 := by decide +kernel

private theorem box5674_15_gram95_run : box5674_15_gram39_right.bind (run row5674Orientation.signs 13 0x3210603221303210213032105062603293212130321021303296) = box5674_15_gram95_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x3210603221303210213032105062603293212130321021303296 box5674_15_gram95_run0_eq (box5674_15_gram95_run8_eq)

private def box5674_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram95_run8 0 0 7 9 (-74831993377562) false).map Grid.toRows)
private def box5674_15_gram95_left : Option (Grid 12) := box5674_15_gram95_leftRows.map Grid.ofRows
private theorem box5674_15_gram95_left_eq : splitChild? row5674Orientation.signs box5674_15_gram95_run8 0 0 7 9 (-74831993377562) false = box5674_15_gram95_left := by decide +kernel

private def box5674_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram95_run8 0 0 7 9 (-74831993377562) true).map Grid.toRows)
private def box5674_15_gram95_right : Option (Grid 12) := box5674_15_gram95_rightRows.map Grid.ofRows
private theorem box5674_15_gram95_right_eq : splitChild? row5674Orientation.signs box5674_15_gram95_run8 0 0 7 9 (-74831993377562) true = box5674_15_gram95_right := by decide +kernel

private theorem box5674_15_gram96_run : box5674_15_gram95_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram95_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram95_left

private def box5674_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram95_left 0 0 1 9 (69752964774495) false).map Grid.toRows)
private def box5674_15_gram96_left : Option (Grid 12) := box5674_15_gram96_leftRows.map Grid.ofRows
private theorem box5674_15_gram96_left_eq : splitChild? row5674Orientation.signs box5674_15_gram95_left 0 0 1 9 (69752964774495) false = box5674_15_gram96_left := by decide +kernel

private def box5674_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram95_left 0 0 1 9 (69752964774495) true).map Grid.toRows)
private def box5674_15_gram96_right : Option (Grid 12) := box5674_15_gram96_rightRows.map Grid.ofRows
private theorem box5674_15_gram96_right_eq : splitChild? row5674Orientation.signs box5674_15_gram95_left 0 0 1 9 (69752964774495) true = box5674_15_gram96_right := by decide +kernel

private theorem box5674_15_gram97_run : box5674_15_gram96_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram96_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram96_left

private def box5674_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram96_left 0 0 7 9 (-97309804089542) false).map Grid.toRows)
private def box5674_15_gram97_left : Option (Grid 12) := box5674_15_gram97_leftRows.map Grid.ofRows
private theorem box5674_15_gram97_left_eq : splitChild? row5674Orientation.signs box5674_15_gram96_left 0 0 7 9 (-97309804089542) false = box5674_15_gram97_left := by decide +kernel

private def box5674_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram96_left 0 0 7 9 (-97309804089542) true).map Grid.toRows)
private def box5674_15_gram97_right : Option (Grid 12) := box5674_15_gram97_rightRows.map Grid.ofRows
private theorem box5674_15_gram97_right_eq : splitChild? row5674Orientation.signs box5674_15_gram96_left 0 0 7 9 (-97309804089542) true = box5674_15_gram97_right := by decide +kernel

private theorem box5674_15_gram98_run : box5674_15_gram97_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram97_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram97_left

private def box5674_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram97_left 0 0 1 9 (50259936057719) false).map Grid.toRows)
private def box5674_15_gram98_left : Option (Grid 12) := box5674_15_gram98_leftRows.map Grid.ofRows
private theorem box5674_15_gram98_left_eq : splitChild? row5674Orientation.signs box5674_15_gram97_left 0 0 1 9 (50259936057719) false = box5674_15_gram98_left := by decide +kernel

private def box5674_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram97_left 0 0 1 9 (50259936057719) true).map Grid.toRows)
private def box5674_15_gram98_right : Option (Grid 12) := box5674_15_gram98_rightRows.map Grid.ofRows
private theorem box5674_15_gram98_right_eq : splitChild? row5674Orientation.signs box5674_15_gram97_left 0 0 1 9 (50259936057719) true = box5674_15_gram98_right := by decide +kernel

private def box5674_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram98_left.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_15_gram99_run0 : Option (Grid 12) := box5674_15_gram99_run0Rows.map Grid.ofRows
private theorem box5674_15_gram99_run0_eq : (box5674_15_gram98_left.bind (run row5674Orientation.signs 1 0x9231)) = box5674_15_gram99_run0 := by decide +kernel

private theorem box5674_15_gram99_run : box5674_15_gram98_left.bind (run row5674Orientation.signs 1 0x9231) = box5674_15_gram99_run0 :=
  box5674_15_gram99_run0_eq

def box5674_15_gram99 : Tree 12 := .close 1 0x9231
private theorem box5674_15_gram99_checked : box5674_15_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram99_run (by decide +kernel)

private def box5674_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram98_right.bind (run row5674Orientation.signs 8 0xa29595bab396ba93b932a397b2939321))).map Grid.toRows)
private def box5674_15_gram100_run0 : Option (Grid 12) := box5674_15_gram100_run0Rows.map Grid.ofRows
private theorem box5674_15_gram100_run0_eq : (box5674_15_gram98_right.bind (run row5674Orientation.signs 8 0xa29595bab396ba93b932a397b2939321)) = box5674_15_gram100_run0 := by decide +kernel

private theorem box5674_15_gram100_run : box5674_15_gram98_right.bind (run row5674Orientation.signs 8 0xa29595bab396ba93b932a397b2939321) = box5674_15_gram100_run0 :=
  box5674_15_gram100_run0_eq

private def box5674_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram100_run0 0 0 3 9 (-114557539565620) false).map Grid.toRows)
private def box5674_15_gram100_left : Option (Grid 12) := box5674_15_gram100_leftRows.map Grid.ofRows
private theorem box5674_15_gram100_left_eq : splitChild? row5674Orientation.signs box5674_15_gram100_run0 0 0 3 9 (-114557539565620) false = box5674_15_gram100_left := by decide +kernel

private def box5674_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram100_run0 0 0 3 9 (-114557539565620) true).map Grid.toRows)
private def box5674_15_gram100_right : Option (Grid 12) := box5674_15_gram100_rightRows.map Grid.ofRows
private theorem box5674_15_gram100_right_eq : splitChild? row5674Orientation.signs box5674_15_gram100_run0 0 0 3 9 (-114557539565620) true = box5674_15_gram100_right := by decide +kernel

private def box5674_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram100_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063b932))).map Grid.toRows)
private def box5674_15_gram101_run0 : Option (Grid 12) := box5674_15_gram101_run0Rows.map Grid.ofRows
private theorem box5674_15_gram101_run0_eq : (box5674_15_gram100_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063b932)) = box5674_15_gram101_run0 := by decide +kernel

private def box5674_15_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram101_run0.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397))).map Grid.toRows)
private def box5674_15_gram101_run8 : Option (Grid 12) := box5674_15_gram101_run8Rows.map Grid.ofRows
private theorem box5674_15_gram101_run8_eq : (box5674_15_gram101_run0.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397)) = box5674_15_gram101_run8 := by decide +kernel

private def box5674_15_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram101_run8.bind (run row5674Orientation.signs 4 0x7632329792a572a5))).map Grid.toRows)
private def box5674_15_gram101_run16 : Option (Grid 12) := box5674_15_gram101_run16Rows.map Grid.ofRows
private theorem box5674_15_gram101_run16_eq : (box5674_15_gram101_run8.bind (run row5674Orientation.signs 4 0x7632329792a572a5)) = box5674_15_gram101_run16 := by decide +kernel

private theorem box5674_15_gram101_run : box5674_15_gram100_left.bind (run row5674Orientation.signs 20 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063b932) = box5674_15_gram101_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063b932 box5674_15_gram101_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397 box5674_15_gram101_run8_eq (box5674_15_gram101_run16_eq))

def box5674_15_gram101 : Tree 12 := .close 20 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063b932
private theorem box5674_15_gram101_checked : box5674_15_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram101_run (by decide +kernel)

private def box5674_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram100_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_15_gram102_run0 : Option (Grid 12) := box5674_15_gram102_run0Rows.map Grid.ofRows
private theorem box5674_15_gram102_run0_eq : (box5674_15_gram100_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_15_gram102_run0 := by decide +kernel

private theorem box5674_15_gram102_run : box5674_15_gram100_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_15_gram102_run0 :=
  box5674_15_gram102_run0_eq

def box5674_15_gram102 : Tree 12 := .close 1 0x9231
private theorem box5674_15_gram102_checked : box5674_15_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram102_run (by decide +kernel)

def box5674_15_gram100 : Tree 12 := .split 8 0xa29595bab396ba93b932a397b2939321 3 9 (-114557539565620) box5674_15_gram101 box5674_15_gram102
private theorem box5674_15_gram100_checked : box5674_15_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram100_run box5674_15_gram100_left_eq box5674_15_gram100_right_eq box5674_15_gram101_checked box5674_15_gram102_checked

def box5674_15_gram98 : Tree 12 := .split 0 0x0 1 9 (50259936057719) box5674_15_gram99 box5674_15_gram100
private theorem box5674_15_gram98_checked : box5674_15_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram98_run box5674_15_gram98_left_eq box5674_15_gram98_right_eq box5674_15_gram99_checked box5674_15_gram100_checked

private def box5674_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram97_right.bind (run row5674Orientation.signs 3 0xa3979321b293))).map Grid.toRows)
private def box5674_15_gram103_run0 : Option (Grid 12) := box5674_15_gram103_run0Rows.map Grid.ofRows
private theorem box5674_15_gram103_run0_eq : (box5674_15_gram97_right.bind (run row5674Orientation.signs 3 0xa3979321b293)) = box5674_15_gram103_run0 := by decide +kernel

private theorem box5674_15_gram103_run : box5674_15_gram97_right.bind (run row5674Orientation.signs 3 0xa3979321b293) = box5674_15_gram103_run0 :=
  box5674_15_gram103_run0_eq

private def box5674_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram103_run0 0 0 3 9 (-114488901983893) false).map Grid.toRows)
private def box5674_15_gram103_left : Option (Grid 12) := box5674_15_gram103_leftRows.map Grid.ofRows
private theorem box5674_15_gram103_left_eq : splitChild? row5674Orientation.signs box5674_15_gram103_run0 0 0 3 9 (-114488901983893) false = box5674_15_gram103_left := by decide +kernel

private def box5674_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram103_run0 0 0 3 9 (-114488901983893) true).map Grid.toRows)
private def box5674_15_gram103_right : Option (Grid 12) := box5674_15_gram103_rightRows.map Grid.ofRows
private theorem box5674_15_gram103_right_eq : splitChild? row5674Orientation.signs box5674_15_gram103_run0 0 0 3 9 (-114488901983893) true = box5674_15_gram103_right := by decide +kernel

private def box5674_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram103_left.bind (run row5674Orientation.signs 8 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b932759095baa397b396ba93b29372939063b932))).map Grid.toRows)
private def box5674_15_gram104_run0 : Option (Grid 12) := box5674_15_gram104_run0Rows.map Grid.ofRows
private theorem box5674_15_gram104_run0_eq : (box5674_15_gram103_left.bind (run row5674Orientation.signs 8 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b932759095baa397b396ba93b29372939063b932)) = box5674_15_gram104_run0 := by decide +kernel

private def box5674_15_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram104_run0.bind (run row5674Orientation.signs 8 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b9327590))).map Grid.toRows)
private def box5674_15_gram104_run8 : Option (Grid 12) := box5674_15_gram104_run8Rows.map Grid.ofRows
private theorem box5674_15_gram104_run8_eq : (box5674_15_gram104_run0.bind (run row5674Orientation.signs 8 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b9327590)) = box5674_15_gram104_run8 := by decide +kernel

private def box5674_15_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram104_run8.bind (run row5674Orientation.signs 8 0x97323210329772a5a29595b3759353b22130532095ba53a7))).map Grid.toRows)
private def box5674_15_gram104_run16 : Option (Grid 12) := box5674_15_gram104_run16Rows.map Grid.ofRows
private theorem box5674_15_gram104_run16_eq : (box5674_15_gram104_run8.bind (run row5674Orientation.signs 8 0x97323210329772a5a29595b3759353b22130532095ba53a7)) = box5674_15_gram104_run16 := by decide +kernel

private def box5674_15_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram104_run16.bind (run row5674Orientation.signs 4 0x97323210329772a5))).map Grid.toRows)
private def box5674_15_gram104_run24 : Option (Grid 12) := box5674_15_gram104_run24Rows.map Grid.ofRows
private theorem box5674_15_gram104_run24_eq : (box5674_15_gram104_run16.bind (run row5674Orientation.signs 4 0x97323210329772a5)) = box5674_15_gram104_run24 := by decide +kernel

private theorem box5674_15_gram104_run : box5674_15_gram103_left.bind (run row5674Orientation.signs 28 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b932759095baa397b396ba93b29372939063b932) = box5674_15_gram104_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b932759095baa397b396ba93b29372939063b932 box5674_15_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b9327590 box5674_15_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x97323210329772a5a29595b3759353b22130532095ba53a7 box5674_15_gram104_run16_eq (box5674_15_gram104_run24_eq)))

def box5674_15_gram104 : Tree 12 := .close 28 0x97323210329772a5a29595b3759353b22130532095ba53a73297509772a5a295a2b3ba93b932759095baa397b396ba93b29372939063b932
private theorem box5674_15_gram104_checked : box5674_15_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram104_run (by decide +kernel)

private def box5674_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram103_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_15_gram105_run0 : Option (Grid 12) := box5674_15_gram105_run0Rows.map Grid.ofRows
private theorem box5674_15_gram105_run0_eq : (box5674_15_gram103_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_15_gram105_run0 := by decide +kernel

private theorem box5674_15_gram105_run : box5674_15_gram103_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_15_gram105_run0 :=
  box5674_15_gram105_run0_eq

def box5674_15_gram105 : Tree 12 := .close 1 0x9231
private theorem box5674_15_gram105_checked : box5674_15_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram105_run (by decide +kernel)

def box5674_15_gram103 : Tree 12 := .split 3 0xa3979321b293 3 9 (-114488901983893) box5674_15_gram104 box5674_15_gram105
private theorem box5674_15_gram103_checked : box5674_15_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram103_run box5674_15_gram103_left_eq box5674_15_gram103_right_eq box5674_15_gram104_checked box5674_15_gram105_checked

def box5674_15_gram97 : Tree 12 := .split 0 0x0 7 9 (-97309804089542) box5674_15_gram98 box5674_15_gram103
private theorem box5674_15_gram97_checked : box5674_15_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram97_run box5674_15_gram97_left_eq box5674_15_gram97_right_eq box5674_15_gram98_checked box5674_15_gram103_checked

private theorem box5674_15_gram106_run : box5674_15_gram96_right.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram96_right :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram96_right

private def box5674_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram96_right 0 0 3 9 (-99191385489834) false).map Grid.toRows)
private def box5674_15_gram106_left : Option (Grid 12) := box5674_15_gram106_leftRows.map Grid.ofRows
private theorem box5674_15_gram106_left_eq : splitChild? row5674Orientation.signs box5674_15_gram96_right 0 0 3 9 (-99191385489834) false = box5674_15_gram106_left := by decide +kernel

private def box5674_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram96_right 0 0 3 9 (-99191385489834) true).map Grid.toRows)
private def box5674_15_gram106_right : Option (Grid 12) := box5674_15_gram106_rightRows.map Grid.ofRows
private theorem box5674_15_gram106_right_eq : splitChild? row5674Orientation.signs box5674_15_gram96_right 0 0 3 9 (-99191385489834) true = box5674_15_gram106_right := by decide +kernel

private def box5674_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram106_left.bind (run row5674Orientation.signs 4 0xb396b932b2939063))).map Grid.toRows)
private def box5674_15_gram107_run0 : Option (Grid 12) := box5674_15_gram107_run0Rows.map Grid.ofRows
private theorem box5674_15_gram107_run0_eq : (box5674_15_gram106_left.bind (run row5674Orientation.signs 4 0xb396b932b2939063)) = box5674_15_gram107_run0 := by decide +kernel

private theorem box5674_15_gram107_run : box5674_15_gram106_left.bind (run row5674Orientation.signs 4 0xb396b932b2939063) = box5674_15_gram107_run0 :=
  box5674_15_gram107_run0_eq

private def box5674_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram107_run0 0 0 7 9 (-97309804089542) false).map Grid.toRows)
private def box5674_15_gram107_left : Option (Grid 12) := box5674_15_gram107_leftRows.map Grid.ofRows
private theorem box5674_15_gram107_left_eq : splitChild? row5674Orientation.signs box5674_15_gram107_run0 0 0 7 9 (-97309804089542) false = box5674_15_gram107_left := by decide +kernel

private def box5674_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram107_run0 0 0 7 9 (-97309804089542) true).map Grid.toRows)
private def box5674_15_gram107_right : Option (Grid 12) := box5674_15_gram107_rightRows.map Grid.ofRows
private theorem box5674_15_gram107_right_eq : splitChild? row5674Orientation.signs box5674_15_gram107_run0 0 0 7 9 (-97309804089542) true = box5674_15_gram107_right := by decide +kernel

private def box5674_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram107_left.bind (run row5674Orientation.signs 4 0xa29595baba93a397))).map Grid.toRows)
private def box5674_15_gram108_run0 : Option (Grid 12) := box5674_15_gram108_run0Rows.map Grid.ofRows
private theorem box5674_15_gram108_run0_eq : (box5674_15_gram107_left.bind (run row5674Orientation.signs 4 0xa29595baba93a397)) = box5674_15_gram108_run0 := by decide +kernel

private theorem box5674_15_gram108_run : box5674_15_gram107_left.bind (run row5674Orientation.signs 4 0xa29595baba93a397) = box5674_15_gram108_run0 :=
  box5674_15_gram108_run0_eq

private def box5674_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram108_run0 0 0 1 9 (89691261184942) false).map Grid.toRows)
private def box5674_15_gram108_left : Option (Grid 12) := box5674_15_gram108_leftRows.map Grid.ofRows
private theorem box5674_15_gram108_left_eq : splitChild? row5674Orientation.signs box5674_15_gram108_run0 0 0 1 9 (89691261184942) false = box5674_15_gram108_left := by decide +kernel

private def box5674_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram108_run0 0 0 1 9 (89691261184942) true).map Grid.toRows)
private def box5674_15_gram108_right : Option (Grid 12) := box5674_15_gram108_rightRows.map Grid.ofRows
private theorem box5674_15_gram108_right_eq : splitChild? row5674Orientation.signs box5674_15_gram108_run0 0 0 1 9 (89691261184942) true = box5674_15_gram108_right := by decide +kernel

private theorem box5674_15_gram109_run : box5674_15_gram108_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram108_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram108_left

private def box5674_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram108_left 0 0 3 9 (-114817286621560) false).map Grid.toRows)
private def box5674_15_gram109_left : Option (Grid 12) := box5674_15_gram109_leftRows.map Grid.ofRows
private theorem box5674_15_gram109_left_eq : splitChild? row5674Orientation.signs box5674_15_gram108_left 0 0 3 9 (-114817286621560) false = box5674_15_gram109_left := by decide +kernel

private def box5674_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram108_left 0 0 3 9 (-114817286621560) true).map Grid.toRows)
private def box5674_15_gram109_right : Option (Grid 12) := box5674_15_gram109_rightRows.map Grid.ofRows
private theorem box5674_15_gram109_right_eq : splitChild? row5674Orientation.signs box5674_15_gram108_left 0 0 3 9 (-114817286621560) true = box5674_15_gram109_right := by decide +kernel

private def box5674_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram109_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063))).map Grid.toRows)
private def box5674_15_gram110_run0 : Option (Grid 12) := box5674_15_gram110_run0Rows.map Grid.ofRows
private theorem box5674_15_gram110_run0_eq : (box5674_15_gram109_left.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063)) = box5674_15_gram110_run0 := by decide +kernel

private def box5674_15_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram110_run0.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095ba))).map Grid.toRows)
private def box5674_15_gram110_run8 : Option (Grid 12) := box5674_15_gram110_run8Rows.map Grid.ofRows
private theorem box5674_15_gram110_run8_eq : (box5674_15_gram110_run0.bind (run row5674Orientation.signs 8 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095ba)) = box5674_15_gram110_run8 := by decide +kernel

private def box5674_15_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram110_run8.bind (run row5674Orientation.signs 3 0x7632329792a5))).map Grid.toRows)
private def box5674_15_gram110_run16 : Option (Grid 12) := box5674_15_gram110_run16Rows.map Grid.ofRows
private theorem box5674_15_gram110_run16_eq : (box5674_15_gram110_run8.bind (run row5674Orientation.signs 3 0x7632329792a5)) = box5674_15_gram110_run16 := by decide +kernel

private theorem box5674_15_gram110_run : box5674_15_gram109_left.bind (run row5674Orientation.signs 19 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063) = box5674_15_gram110_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063 box5674_15_gram110_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095ba box5674_15_gram110_run8_eq (box5674_15_gram110_run16_eq))

def box5674_15_gram110 : Tree 12 := .close 19 0x7632329792a572a5a295a2b3b2a3b3a2ba32759095baa397b396a2b3ba937693b29372939063
private theorem box5674_15_gram110_checked : box5674_15_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram110_run (by decide +kernel)

private def box5674_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram109_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b3a2ba32759095baa2b3ba93b29372939063b932))).map Grid.toRows)
private def box5674_15_gram111_run0 : Option (Grid 12) := box5674_15_gram111_run0Rows.map Grid.ofRows
private theorem box5674_15_gram111_run0_eq : (box5674_15_gram109_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b3a2ba32759095baa2b3ba93b29372939063b932)) = box5674_15_gram111_run0 := by decide +kernel

private def box5674_15_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram111_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b3b3a2ba32))).map Grid.toRows)
private def box5674_15_gram111_run8 : Option (Grid 12) := box5674_15_gram111_run8Rows.map Grid.ofRows
private theorem box5674_15_gram111_run8_eq : (box5674_15_gram111_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b3b3a2ba32)) = box5674_15_gram111_run8 := by decide +kernel

private theorem box5674_15_gram111_run : box5674_15_gram109_right.bind (run row5674Orientation.signs 13 0x72a5a295a2b3b3a2ba32759095baa2b3ba93b29372939063b932) = box5674_15_gram111_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5a295a2b3b3a2ba32759095baa2b3ba93b29372939063b932 box5674_15_gram111_run0_eq (box5674_15_gram111_run8_eq)

def box5674_15_gram111 : Tree 12 := .close 13 0x72a5a295a2b3b3a2ba32759095baa2b3ba93b29372939063b932
private theorem box5674_15_gram111_checked : box5674_15_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram111_run (by decide +kernel)

def box5674_15_gram109 : Tree 12 := .split 0 0x0 3 9 (-114817286621560) box5674_15_gram110 box5674_15_gram111
private theorem box5674_15_gram109_checked : box5674_15_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram109_run box5674_15_gram109_left_eq box5674_15_gram109_right_eq box5674_15_gram110_checked box5674_15_gram111_checked

private def box5674_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram108_right.bind (run row5674Orientation.signs 8 0xb29153a7b396b1947590b43095baa1b3ba93b162b06253205062b932b2936592439140919261))).map Grid.toRows)
private def box5674_15_gram112_run0 : Option (Grid 12) := box5674_15_gram112_run0Rows.map Grid.ofRows
private theorem box5674_15_gram112_run0_eq : (box5674_15_gram108_right.bind (run row5674Orientation.signs 8 0xb29153a7b396b1947590b43095baa1b3ba93b162b06253205062b932b2936592439140919261)) = box5674_15_gram112_run0 := by decide +kernel

private def box5674_15_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram112_run0.bind (run row5674Orientation.signs 8 0xb29153a7b396b1947590b43095baa1b3ba93b162b062))).map Grid.toRows)
private def box5674_15_gram112_run8 : Option (Grid 12) := box5674_15_gram112_run8Rows.map Grid.ofRows
private theorem box5674_15_gram112_run8_eq : (box5674_15_gram112_run0.bind (run row5674Orientation.signs 8 0xb29153a7b396b1947590b43095baa1b3ba93b162b062)) = box5674_15_gram112_run8 := by decide +kernel

private def box5674_15_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram112_run8.bind (run row5674Orientation.signs 3 0xb29153a7b396))).map Grid.toRows)
private def box5674_15_gram112_run16 : Option (Grid 12) := box5674_15_gram112_run16Rows.map Grid.ofRows
private theorem box5674_15_gram112_run16_eq : (box5674_15_gram112_run8.bind (run row5674Orientation.signs 3 0xb29153a7b396)) = box5674_15_gram112_run16 := by decide +kernel

private theorem box5674_15_gram112_run : box5674_15_gram108_right.bind (run row5674Orientation.signs 19 0xb29153a7b396b1947590b43095baa1b3ba93b162b06253205062b932b2936592439140919261) = box5674_15_gram112_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xb29153a7b396b1947590b43095baa1b3ba93b162b06253205062b932b2936592439140919261 box5674_15_gram112_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xb29153a7b396b1947590b43095baa1b3ba93b162b062 box5674_15_gram112_run8_eq (box5674_15_gram112_run16_eq))

private def box5674_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram112_run16 0 0 3 9 (-114817286621560) false).map Grid.toRows)
private def box5674_15_gram112_left : Option (Grid 12) := box5674_15_gram112_leftRows.map Grid.ofRows
private theorem box5674_15_gram112_left_eq : splitChild? row5674Orientation.signs box5674_15_gram112_run16 0 0 3 9 (-114817286621560) false = box5674_15_gram112_left := by decide +kernel

private def box5674_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram112_run16 0 0 3 9 (-114817286621560) true).map Grid.toRows)
private def box5674_15_gram112_right : Option (Grid 12) := box5674_15_gram112_rightRows.map Grid.ofRows
private theorem box5674_15_gram112_right_eq : splitChild? row5674Orientation.signs box5674_15_gram112_run16 0 0 3 9 (-114817286621560) true = box5674_15_gram112_right := by decide +kernel

private def box5674_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram112_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram113_run0 : Option (Grid 12) := box5674_15_gram113_run0Rows.map Grid.ofRows
private theorem box5674_15_gram113_run0_eq : (box5674_15_gram112_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram113_run0 := by decide +kernel

private theorem box5674_15_gram113_run : box5674_15_gram112_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram113_run0 :=
  box5674_15_gram113_run0_eq

def box5674_15_gram113 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram113_checked : box5674_15_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram113_run (by decide +kernel)

private def box5674_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram112_right.bind (run row5674Orientation.signs 8 0xa1b2ba32a132a2b1b2612130a3973296a295b19495b3a2b3ba93b293a1939263b932))).map Grid.toRows)
private def box5674_15_gram114_run0 : Option (Grid 12) := box5674_15_gram114_run0Rows.map Grid.ofRows
private theorem box5674_15_gram114_run0_eq : (box5674_15_gram112_right.bind (run row5674Orientation.signs 8 0xa1b2ba32a132a2b1b2612130a3973296a295b19495b3a2b3ba93b293a1939263b932)) = box5674_15_gram114_run0 := by decide +kernel

private def box5674_15_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram114_run0.bind (run row5674Orientation.signs 8 0xa1b2ba32a132a2b1b2612130a3973296a295))).map Grid.toRows)
private def box5674_15_gram114_run8 : Option (Grid 12) := box5674_15_gram114_run8Rows.map Grid.ofRows
private theorem box5674_15_gram114_run8_eq : (box5674_15_gram114_run0.bind (run row5674Orientation.signs 8 0xa1b2ba32a132a2b1b2612130a3973296a295)) = box5674_15_gram114_run8 := by decide +kernel

private def box5674_15_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram114_run8.bind (run row5674Orientation.signs 1 0xa1b2))).map Grid.toRows)
private def box5674_15_gram114_run16 : Option (Grid 12) := box5674_15_gram114_run16Rows.map Grid.ofRows
private theorem box5674_15_gram114_run16_eq : (box5674_15_gram114_run8.bind (run row5674Orientation.signs 1 0xa1b2)) = box5674_15_gram114_run16 := by decide +kernel

private theorem box5674_15_gram114_run : box5674_15_gram112_right.bind (run row5674Orientation.signs 17 0xa1b2ba32a132a2b1b2612130a3973296a295b19495b3a2b3ba93b293a1939263b932) = box5674_15_gram114_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xa1b2ba32a132a2b1b2612130a3973296a295b19495b3a2b3ba93b293a1939263b932 box5674_15_gram114_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xa1b2ba32a132a2b1b2612130a3973296a295 box5674_15_gram114_run8_eq (box5674_15_gram114_run16_eq))

def box5674_15_gram114 : Tree 12 := .close 17 0xa1b2ba32a132a2b1b2612130a3973296a295b19495b3a2b3ba93b293a1939263b932
private theorem box5674_15_gram114_checked : box5674_15_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram114_run (by decide +kernel)

def box5674_15_gram112 : Tree 12 := .split 19 0xb29153a7b396b1947590b43095baa1b3ba93b162b06253205062b932b2936592439140919261 3 9 (-114817286621560) box5674_15_gram113 box5674_15_gram114
private theorem box5674_15_gram112_checked : box5674_15_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram112_run box5674_15_gram112_left_eq box5674_15_gram112_right_eq box5674_15_gram113_checked box5674_15_gram114_checked

def box5674_15_gram108 : Tree 12 := .split 4 0xa29595baba93a397 1 9 (89691261184942) box5674_15_gram109 box5674_15_gram112
private theorem box5674_15_gram108_checked : box5674_15_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram108_run box5674_15_gram108_left_eq box5674_15_gram108_right_eq box5674_15_gram109_checked box5674_15_gram112_checked

private def box5674_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram107_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_15_gram115_run0 : Option (Grid 12) := box5674_15_gram115_run0Rows.map Grid.ofRows
private theorem box5674_15_gram115_run0_eq : (box5674_15_gram107_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_15_gram115_run0 := by decide +kernel

private theorem box5674_15_gram115_run : box5674_15_gram107_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_15_gram115_run0 :=
  box5674_15_gram115_run0_eq

private def box5674_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram115_run0 0 0 1 9 (89691261184942) false).map Grid.toRows)
private def box5674_15_gram115_left : Option (Grid 12) := box5674_15_gram115_leftRows.map Grid.ofRows
private theorem box5674_15_gram115_left_eq : splitChild? row5674Orientation.signs box5674_15_gram115_run0 0 0 1 9 (89691261184942) false = box5674_15_gram115_left := by decide +kernel

private def box5674_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram115_run0 0 0 1 9 (89691261184942) true).map Grid.toRows)
private def box5674_15_gram115_right : Option (Grid 12) := box5674_15_gram115_rightRows.map Grid.ofRows
private theorem box5674_15_gram115_right_eq : splitChild? row5674Orientation.signs box5674_15_gram115_run0 0 0 1 9 (89691261184942) true = box5674_15_gram115_right := by decide +kernel

private theorem box5674_15_gram116_run : box5674_15_gram115_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram115_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram115_left

private def box5674_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram115_left 0 0 3 9 (-114817286621560) false).map Grid.toRows)
private def box5674_15_gram116_left : Option (Grid 12) := box5674_15_gram116_leftRows.map Grid.ofRows
private theorem box5674_15_gram116_left_eq : splitChild? row5674Orientation.signs box5674_15_gram115_left 0 0 3 9 (-114817286621560) false = box5674_15_gram116_left := by decide +kernel

private def box5674_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram115_left 0 0 3 9 (-114817286621560) true).map Grid.toRows)
private def box5674_15_gram116_right : Option (Grid 12) := box5674_15_gram116_rightRows.map Grid.ofRows
private theorem box5674_15_gram116_right_eq : splitChild? row5674Orientation.signs box5674_15_gram115_left 0 0 3 9 (-114817286621560) true = box5674_15_gram116_right := by decide +kernel

private def box5674_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram116_left.bind (run row5674Orientation.signs 8 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3759095bab396ba93b29372939063b932))).map Grid.toRows)
private def box5674_15_gram117_run0 : Option (Grid 12) := box5674_15_gram117_run0Rows.map Grid.ofRows
private theorem box5674_15_gram117_run0_eq : (box5674_15_gram116_left.bind (run row5674Orientation.signs 8 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3759095bab396ba93b29372939063b932)) = box5674_15_gram117_run0 := by decide +kernel

private def box5674_15_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram117_run0.bind (run row5674Orientation.signs 8 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3))).map Grid.toRows)
private def box5674_15_gram117_run8 : Option (Grid 12) := box5674_15_gram117_run8Rows.map Grid.ofRows
private theorem box5674_15_gram117_run8_eq : (box5674_15_gram117_run0.bind (run row5674Orientation.signs 8 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3)) = box5674_15_gram117_run8 := by decide +kernel

private def box5674_15_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram117_run8.bind (run row5674Orientation.signs 7 0x97323210329772a5759353b22130))).map Grid.toRows)
private def box5674_15_gram117_run16 : Option (Grid 12) := box5674_15_gram117_run16Rows.map Grid.ofRows
private theorem box5674_15_gram117_run16_eq : (box5674_15_gram117_run8.bind (run row5674Orientation.signs 7 0x97323210329772a5759353b22130)) = box5674_15_gram117_run16 := by decide +kernel

private theorem box5674_15_gram117_run : box5674_15_gram116_left.bind (run row5674Orientation.signs 23 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3759095bab396ba93b29372939063b932) = box5674_15_gram117_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3759095bab396ba93b29372939063b932 box5674_15_gram117_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3 box5674_15_gram117_run8_eq (box5674_15_gram117_run16_eq))

def box5674_15_gram117 : Tree 12 := .close 23 0x97323210329772a5759353b22130532053a7a2973297509772a5a295a2b3759095bab396ba93b29372939063b932
private theorem box5674_15_gram117_checked : box5674_15_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram117_run (by decide +kernel)

private def box5674_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram116_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2937293759095baa397ba9392639063b932))).map Grid.toRows)
private def box5674_15_gram118_run0 : Option (Grid 12) := box5674_15_gram118_run0Rows.map Grid.ofRows
private theorem box5674_15_gram118_run0_eq : (box5674_15_gram116_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2937293759095baa397ba9392639063b932)) = box5674_15_gram118_run0 := by decide +kernel

private def box5674_15_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram118_run0.bind (run row5674Orientation.signs 4 0x72a5a295a2b3b293))).map Grid.toRows)
private def box5674_15_gram118_run8 : Option (Grid 12) := box5674_15_gram118_run8Rows.map Grid.ofRows
private theorem box5674_15_gram118_run8_eq : (box5674_15_gram118_run0.bind (run row5674Orientation.signs 4 0x72a5a295a2b3b293)) = box5674_15_gram118_run8 := by decide +kernel

private theorem box5674_15_gram118_run : box5674_15_gram116_right.bind (run row5674Orientation.signs 12 0x72a5a295a2b3b2937293759095baa397ba9392639063b932) = box5674_15_gram118_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x72a5a295a2b3b2937293759095baa397ba9392639063b932 box5674_15_gram118_run0_eq (box5674_15_gram118_run8_eq)

def box5674_15_gram118 : Tree 12 := .close 12 0x72a5a295a2b3b2937293759095baa397ba9392639063b932
private theorem box5674_15_gram118_checked : box5674_15_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram118_run (by decide +kernel)

def box5674_15_gram116 : Tree 12 := .split 0 0x0 3 9 (-114817286621560) box5674_15_gram117 box5674_15_gram118
private theorem box5674_15_gram116_checked : box5674_15_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram116_run box5674_15_gram116_left_eq box5674_15_gram116_right_eq box5674_15_gram117_checked box5674_15_gram118_checked

private def box5674_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram115_right.bind (run row5674Orientation.signs 7 0xb4966492b1624291421040919261))).map Grid.toRows)
private def box5674_15_gram119_run0 : Option (Grid 12) := box5674_15_gram119_run0Rows.map Grid.ofRows
private theorem box5674_15_gram119_run0_eq : (box5674_15_gram115_right.bind (run row5674Orientation.signs 7 0xb4966492b1624291421040919261)) = box5674_15_gram119_run0 := by decide +kernel

private theorem box5674_15_gram119_run : box5674_15_gram115_right.bind (run row5674Orientation.signs 7 0xb4966492b1624291421040919261) = box5674_15_gram119_run0 :=
  box5674_15_gram119_run0_eq

private def box5674_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram119_run0 0 0 3 9 (-114817286621560) false).map Grid.toRows)
private def box5674_15_gram119_left : Option (Grid 12) := box5674_15_gram119_leftRows.map Grid.ofRows
private theorem box5674_15_gram119_left_eq : splitChild? row5674Orientation.signs box5674_15_gram119_run0 0 0 3 9 (-114817286621560) false = box5674_15_gram119_left := by decide +kernel

private def box5674_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram119_run0 0 0 3 9 (-114817286621560) true).map Grid.toRows)
private def box5674_15_gram119_right : Option (Grid 12) := box5674_15_gram119_rightRows.map Grid.ofRows
private theorem box5674_15_gram119_right_eq : splitChild? row5674Orientation.signs box5674_15_gram119_run0 0 0 3 9 (-114817286621560) true = box5674_15_gram119_right := by decide +kernel

private def box5674_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram119_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram120_run0 : Option (Grid 12) := box5674_15_gram120_run0Rows.map Grid.ofRows
private theorem box5674_15_gram120_run0_eq : (box5674_15_gram119_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram120_run0 := by decide +kernel

private theorem box5674_15_gram120_run : box5674_15_gram119_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram120_run0 :=
  box5674_15_gram120_run0_eq

def box5674_15_gram120 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram120_checked : box5674_15_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram120_run (by decide +kernel)

private def box5674_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram119_right.bind (run row5674Orientation.signs 8 0xb194b162b952b261b92121303296b194b2939263b932))).map Grid.toRows)
private def box5674_15_gram121_run0 : Option (Grid 12) := box5674_15_gram121_run0Rows.map Grid.ofRows
private theorem box5674_15_gram121_run0_eq : (box5674_15_gram119_right.bind (run row5674Orientation.signs 8 0xb194b162b952b261b92121303296b194b2939263b932)) = box5674_15_gram121_run0 := by decide +kernel

private def box5674_15_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram121_run0.bind (run row5674Orientation.signs 3 0xb194b162b952))).map Grid.toRows)
private def box5674_15_gram121_run8 : Option (Grid 12) := box5674_15_gram121_run8Rows.map Grid.ofRows
private theorem box5674_15_gram121_run8_eq : (box5674_15_gram121_run0.bind (run row5674Orientation.signs 3 0xb194b162b952)) = box5674_15_gram121_run8 := by decide +kernel

private theorem box5674_15_gram121_run : box5674_15_gram119_right.bind (run row5674Orientation.signs 11 0xb194b162b952b261b92121303296b194b2939263b932) = box5674_15_gram121_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xb194b162b952b261b92121303296b194b2939263b932 box5674_15_gram121_run0_eq (box5674_15_gram121_run8_eq)

def box5674_15_gram121 : Tree 12 := .close 11 0xb194b162b952b261b92121303296b194b2939263b932
private theorem box5674_15_gram121_checked : box5674_15_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram121_run (by decide +kernel)

def box5674_15_gram119 : Tree 12 := .split 7 0xb4966492b1624291421040919261 3 9 (-114817286621560) box5674_15_gram120 box5674_15_gram121
private theorem box5674_15_gram119_checked : box5674_15_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram119_run box5674_15_gram119_left_eq box5674_15_gram119_right_eq box5674_15_gram120_checked box5674_15_gram121_checked

def box5674_15_gram115 : Tree 12 := .split 1 0xa397 1 9 (89691261184942) box5674_15_gram116 box5674_15_gram119
private theorem box5674_15_gram115_checked : box5674_15_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram115_run box5674_15_gram115_left_eq box5674_15_gram115_right_eq box5674_15_gram116_checked box5674_15_gram119_checked

def box5674_15_gram107 : Tree 12 := .split 4 0xb396b932b2939063 7 9 (-97309804089542) box5674_15_gram108 box5674_15_gram115
private theorem box5674_15_gram107_checked : box5674_15_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram107_run box5674_15_gram107_left_eq box5674_15_gram107_right_eq box5674_15_gram108_checked box5674_15_gram115_checked

private def box5674_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram106_right.bind (run row5674Orientation.signs 8 0xb095b9329321b2963296b2939263b932))).map Grid.toRows)
private def box5674_15_gram122_run0 : Option (Grid 12) := box5674_15_gram122_run0Rows.map Grid.ofRows
private theorem box5674_15_gram122_run0_eq : (box5674_15_gram106_right.bind (run row5674Orientation.signs 8 0xb095b9329321b2963296b2939263b932)) = box5674_15_gram122_run0 := by decide +kernel

private theorem box5674_15_gram122_run : box5674_15_gram106_right.bind (run row5674Orientation.signs 8 0xb095b9329321b2963296b2939263b932) = box5674_15_gram122_run0 :=
  box5674_15_gram122_run0_eq

def box5674_15_gram122 : Tree 12 := .close 8 0xb095b9329321b2963296b2939263b932
private theorem box5674_15_gram122_checked : box5674_15_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram122_run (by decide +kernel)

def box5674_15_gram106 : Tree 12 := .split 0 0x0 3 9 (-99191385489834) box5674_15_gram107 box5674_15_gram122
private theorem box5674_15_gram106_checked : box5674_15_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram106_run box5674_15_gram106_left_eq box5674_15_gram106_right_eq box5674_15_gram107_checked box5674_15_gram122_checked

def box5674_15_gram96 : Tree 12 := .split 0 0x0 1 9 (69752964774495) box5674_15_gram97 box5674_15_gram106
private theorem box5674_15_gram96_checked : box5674_15_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram96_run box5674_15_gram96_left_eq box5674_15_gram96_right_eq box5674_15_gram97_checked box5674_15_gram106_checked

private theorem box5674_15_gram123_run : box5674_15_gram95_right.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram95_right :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram95_right

private def box5674_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram95_right 0 0 1 9 (69752964774495) false).map Grid.toRows)
private def box5674_15_gram123_left : Option (Grid 12) := box5674_15_gram123_leftRows.map Grid.ofRows
private theorem box5674_15_gram123_left_eq : splitChild? row5674Orientation.signs box5674_15_gram95_right 0 0 1 9 (69752964774495) false = box5674_15_gram123_left := by decide +kernel

private def box5674_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram95_right 0 0 1 9 (69752964774495) true).map Grid.toRows)
private def box5674_15_gram123_right : Option (Grid 12) := box5674_15_gram123_rightRows.map Grid.ofRows
private theorem box5674_15_gram123_right_eq : splitChild? row5674Orientation.signs box5674_15_gram95_right 0 0 1 9 (69752964774495) true = box5674_15_gram123_right := by decide +kernel

private def box5674_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram123_left.bind (run row5674Orientation.signs 4 0x76939063b9329321))).map Grid.toRows)
private def box5674_15_gram124_run0 : Option (Grid 12) := box5674_15_gram124_run0Rows.map Grid.ofRows
private theorem box5674_15_gram124_run0_eq : (box5674_15_gram123_left.bind (run row5674Orientation.signs 4 0x76939063b9329321)) = box5674_15_gram124_run0 := by decide +kernel

private theorem box5674_15_gram124_run : box5674_15_gram123_left.bind (run row5674Orientation.signs 4 0x76939063b9329321) = box5674_15_gram124_run0 :=
  box5674_15_gram124_run0_eq

private def box5674_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram124_run0 0 0 7 9 (-52354182665582) false).map Grid.toRows)
private def box5674_15_gram124_left : Option (Grid 12) := box5674_15_gram124_leftRows.map Grid.ofRows
private theorem box5674_15_gram124_left_eq : splitChild? row5674Orientation.signs box5674_15_gram124_run0 0 0 7 9 (-52354182665582) false = box5674_15_gram124_left := by decide +kernel

private def box5674_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram124_run0 0 0 7 9 (-52354182665582) true).map Grid.toRows)
private def box5674_15_gram124_right : Option (Grid 12) := box5674_15_gram124_rightRows.map Grid.ofRows
private theorem box5674_15_gram124_right_eq : splitChild? row5674Orientation.signs box5674_15_gram124_run0 0 0 7 9 (-52354182665582) true = box5674_15_gram124_right := by decide +kernel

private theorem box5674_15_gram125_run : box5674_15_gram124_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram124_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram124_left

private def box5674_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram124_left 0 0 1 9 (53457911240376) false).map Grid.toRows)
private def box5674_15_gram125_left : Option (Grid 12) := box5674_15_gram125_leftRows.map Grid.ofRows
private theorem box5674_15_gram125_left_eq : splitChild? row5674Orientation.signs box5674_15_gram124_left 0 0 1 9 (53457911240376) false = box5674_15_gram125_left := by decide +kernel

private def box5674_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram124_left 0 0 1 9 (53457911240376) true).map Grid.toRows)
private def box5674_15_gram125_right : Option (Grid 12) := box5674_15_gram125_rightRows.map Grid.ofRows
private theorem box5674_15_gram125_right_eq : splitChild? row5674Orientation.signs box5674_15_gram124_left 0 0 1 9 (53457911240376) true = box5674_15_gram125_right := by decide +kernel

private def box5674_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram125_left.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_15_gram126_run0 : Option (Grid 12) := box5674_15_gram126_run0Rows.map Grid.ofRows
private theorem box5674_15_gram126_run0_eq : (box5674_15_gram125_left.bind (run row5674Orientation.signs 1 0x9231)) = box5674_15_gram126_run0 := by decide +kernel

private theorem box5674_15_gram126_run : box5674_15_gram125_left.bind (run row5674Orientation.signs 1 0x9231) = box5674_15_gram126_run0 :=
  box5674_15_gram126_run0_eq

def box5674_15_gram126 : Tree 12 := .close 1 0x9231
private theorem box5674_15_gram126_checked : box5674_15_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram126_run (by decide +kernel)

private def box5674_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram125_right.bind (run row5674Orientation.signs 2 0x42104091))).map Grid.toRows)
private def box5674_15_gram127_run0 : Option (Grid 12) := box5674_15_gram127_run0Rows.map Grid.ofRows
private theorem box5674_15_gram127_run0_eq : (box5674_15_gram125_right.bind (run row5674Orientation.signs 2 0x42104091)) = box5674_15_gram127_run0 := by decide +kernel

private theorem box5674_15_gram127_run : box5674_15_gram125_right.bind (run row5674Orientation.signs 2 0x42104091) = box5674_15_gram127_run0 :=
  box5674_15_gram127_run0_eq

private def box5674_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram127_run0 0 0 3 9 (-114579770806248) false).map Grid.toRows)
private def box5674_15_gram127_left : Option (Grid 12) := box5674_15_gram127_leftRows.map Grid.ofRows
private theorem box5674_15_gram127_left_eq : splitChild? row5674Orientation.signs box5674_15_gram127_run0 0 0 3 9 (-114579770806248) false = box5674_15_gram127_left := by decide +kernel

private def box5674_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram127_run0 0 0 3 9 (-114579770806248) true).map Grid.toRows)
private def box5674_15_gram127_right : Option (Grid 12) := box5674_15_gram127_rightRows.map Grid.ofRows
private theorem box5674_15_gram127_right_eq : splitChild? row5674Orientation.signs box5674_15_gram127_run0 0 0 3 9 (-114579770806248) true = box5674_15_gram127_right := by decide +kernel

private def box5674_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram127_left.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796b39671967693b2937293907390634391))).map Grid.toRows)
private def box5674_15_gram128_run0 : Option (Grid 12) := box5674_15_gram128_run0Rows.map Grid.ofRows
private theorem box5674_15_gram128_run0_eq : (box5674_15_gram127_left.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796b39671967693b2937293907390634391)) = box5674_15_gram128_run0 := by decide +kernel

private def box5674_15_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram128_run0.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796))).map Grid.toRows)
private def box5674_15_gram128_run8 : Option (Grid 12) := box5674_15_gram128_run8Rows.map Grid.ofRows
private theorem box5674_15_gram128_run8_eq : (box5674_15_gram128_run0.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796)) = box5674_15_gram128_run8 := by decide +kernel

private def box5674_15_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram128_run8.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173))).map Grid.toRows)
private def box5674_15_gram128_run16 : Option (Grid 12) := box5674_15_gram128_run16Rows.map Grid.ofRows
private theorem box5674_15_gram128_run16_eq : (box5674_15_gram128_run8.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173)) = box5674_15_gram128_run16 := by decide +kernel

private def box5674_15_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram128_run16.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b3))).map Grid.toRows)
private def box5674_15_gram128_run24 : Option (Grid 12) := box5674_15_gram128_run24Rows.map Grid.ofRows
private theorem box5674_15_gram128_run24_eq : (box5674_15_gram128_run16.bind (run row5674Orientation.signs 8 0x72a5a2b1a2957294b1848174759074b8a1b3)) = box5674_15_gram128_run24 := by decide +kernel

private def box5674_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram128_run24.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_15_gram128_run32 : Option (Grid 12) := box5674_15_gram128_run32Rows.map Grid.ofRows
private theorem box5674_15_gram128_run32_eq : (box5674_15_gram128_run24.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_15_gram128_run32 := by decide +kernel

private theorem box5674_15_gram128_run : box5674_15_gram127_left.bind (run row5674Orientation.signs 33 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796b39671967693b2937293907390634391) = box5674_15_gram128_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796b39671967693b2937293907390634391 box5674_15_gram128_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796 box5674_15_gram128_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173 box5674_15_gram128_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a2b1a2957294b1848174759074b8a1b3 box5674_15_gram128_run24_eq (box5674_15_gram128_run32_eq))))

def box5674_15_gram128 : Tree 12 := .close 33 0x72a5a2b1a2957294b1848174759074b8a1b35062b4324291b430423095baba93a173b162b062b932409165a7a697a397b796b39671967693b2937293907390634391
private theorem box5674_15_gram128_checked : box5674_15_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram128_run (by decide +kernel)

private def box5674_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram127_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_15_gram129_run0 : Option (Grid 12) := box5674_15_gram129_run0Rows.map Grid.ofRows
private theorem box5674_15_gram129_run0_eq : (box5674_15_gram127_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_15_gram129_run0 := by decide +kernel

private theorem box5674_15_gram129_run : box5674_15_gram127_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_15_gram129_run0 :=
  box5674_15_gram129_run0_eq

def box5674_15_gram129 : Tree 12 := .close 1 0x9231
private theorem box5674_15_gram129_checked : box5674_15_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram129_run (by decide +kernel)

def box5674_15_gram127 : Tree 12 := .split 2 0x42104091 3 9 (-114579770806248) box5674_15_gram128 box5674_15_gram129
private theorem box5674_15_gram127_checked : box5674_15_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram125_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram127_run box5674_15_gram127_left_eq box5674_15_gram127_right_eq box5674_15_gram128_checked box5674_15_gram129_checked

def box5674_15_gram125 : Tree 12 := .split 0 0x0 1 9 (53457911240376) box5674_15_gram126 box5674_15_gram127
private theorem box5674_15_gram125_checked : box5674_15_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram125_run box5674_15_gram125_left_eq box5674_15_gram125_right_eq box5674_15_gram126_checked box5674_15_gram127_checked

private def box5674_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram124_right.bind (run row5674Orientation.signs 8 0xb052a691403150974391759095baba96b932b293a1739173b0739073506265a7a697a397b7967196907676917190))).map Grid.toRows)
private def box5674_15_gram130_run0 : Option (Grid 12) := box5674_15_gram130_run0Rows.map Grid.ofRows
private theorem box5674_15_gram130_run0_eq : (box5674_15_gram124_right.bind (run row5674Orientation.signs 8 0xb052a691403150974391759095baba96b932b293a1739173b0739073506265a7a697a397b7967196907676917190)) = box5674_15_gram130_run0 := by decide +kernel

private def box5674_15_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram130_run0.bind (run row5674Orientation.signs 8 0xb052a691403150974391759095baba96b932b293a1739173b07390735062))).map Grid.toRows)
private def box5674_15_gram130_run8 : Option (Grid 12) := box5674_15_gram130_run8Rows.map Grid.ofRows
private theorem box5674_15_gram130_run8_eq : (box5674_15_gram130_run0.bind (run row5674Orientation.signs 8 0xb052a691403150974391759095baba96b932b293a1739173b07390735062)) = box5674_15_gram130_run8 := by decide +kernel

private def box5674_15_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram130_run8.bind (run row5674Orientation.signs 7 0xb052a691403150974391759095ba))).map Grid.toRows)
private def box5674_15_gram130_run16 : Option (Grid 12) := box5674_15_gram130_run16Rows.map Grid.ofRows
private theorem box5674_15_gram130_run16_eq : (box5674_15_gram130_run8.bind (run row5674Orientation.signs 7 0xb052a691403150974391759095ba)) = box5674_15_gram130_run16 := by decide +kernel

private theorem box5674_15_gram130_run : box5674_15_gram124_right.bind (run row5674Orientation.signs 23 0xb052a691403150974391759095baba96b932b293a1739173b0739073506265a7a697a397b7967196907676917190) = box5674_15_gram130_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0xb052a691403150974391759095baba96b932b293a1739173b0739073506265a7a697a397b7967196907676917190 box5674_15_gram130_run0_eq (run_from_eq row5674Orientation.signs 8 7 0xb052a691403150974391759095baba96b932b293a1739173b07390735062 box5674_15_gram130_run8_eq (box5674_15_gram130_run16_eq))

private def box5674_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram130_run16 0 0 3 9 (-114486535375655) false).map Grid.toRows)
private def box5674_15_gram130_left : Option (Grid 12) := box5674_15_gram130_leftRows.map Grid.ofRows
private theorem box5674_15_gram130_left_eq : splitChild? row5674Orientation.signs box5674_15_gram130_run16 0 0 3 9 (-114486535375655) false = box5674_15_gram130_left := by decide +kernel

private def box5674_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram130_run16 0 0 3 9 (-114486535375655) true).map Grid.toRows)
private def box5674_15_gram130_right : Option (Grid 12) := box5674_15_gram130_rightRows.map Grid.ofRows
private theorem box5674_15_gram130_right_eq : splitChild? row5674Orientation.signs box5674_15_gram130_run16 0 0 3 9 (-114486535375655) true = box5674_15_gram130_right := by decide +kernel

private def box5674_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram130_left.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693b293b0937093917390739063b9324391))).map Grid.toRows)
private def box5674_15_gram131_run0 : Option (Grid 12) := box5674_15_gram131_run0Rows.map Grid.ofRows
private theorem box5674_15_gram131_run0_eq : (box5674_15_gram130_left.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693b293b0937093917390739063b9324391)) = box5674_15_gram131_run0 := by decide +kernel

private def box5674_15_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run0.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693))).map Grid.toRows)
private def box5674_15_gram131_run8 : Option (Grid 12) := box5674_15_gram131_run8Rows.map Grid.ofRows
private theorem box5674_15_gram131_run8_eq : (box5674_15_gram131_run0.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693)) = box5674_15_gram131_run8 := by decide +kernel

private def box5674_15_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run8.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095ba))).map Grid.toRows)
private def box5674_15_gram131_run16 : Option (Grid 12) := box5674_15_gram131_run16Rows.map Grid.ofRows
private theorem box5674_15_gram131_run16_eq : (box5674_15_gram131_run8.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095ba)) = box5674_15_gram131_run16 := by decide +kernel

private def box5674_15_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run16.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162))).map Grid.toRows)
private def box5674_15_gram131_run24 : Option (Grid 12) := box5674_15_gram131_run24Rows.map Grid.ofRows
private theorem box5674_15_gram131_run24_eq : (box5674_15_gram131_run16.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162)) = box5674_15_gram131_run24 := by decide +kernel

private def box5674_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run24.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba))).map Grid.toRows)
private def box5674_15_gram131_run32 : Option (Grid 12) := box5674_15_gram131_run32Rows.map Grid.ofRows
private theorem box5674_15_gram131_run32_eq : (box5674_15_gram131_run24.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba)) = box5674_15_gram131_run32 := by decide +kernel

private def box5674_15_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run32.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b184))).map Grid.toRows)
private def box5674_15_gram131_run40 : Option (Grid 12) := box5674_15_gram131_run40Rows.map Grid.ofRows
private theorem box5674_15_gram131_run40_eq : (box5674_15_gram131_run32.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b184)) = box5674_15_gram131_run40 := by decide +kernel

private def box5674_15_gram131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run40.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba))).map Grid.toRows)
private def box5674_15_gram131_run48 : Option (Grid 12) := box5674_15_gram131_run48Rows.map Grid.ofRows
private theorem box5674_15_gram131_run48_eq : (box5674_15_gram131_run40.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba)) = box5674_15_gram131_run48 := by decide +kernel

private def box5674_15_gram131_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run48.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b052))).map Grid.toRows)
private def box5674_15_gram131_run56 : Option (Grid 12) := box5674_15_gram131_run56Rows.map Grid.ofRows
private theorem box5674_15_gram131_run56_eq : (box5674_15_gram131_run48.bind (run row5674Orientation.signs 8 0x70a9a0b870b8b0a8a8b7b796b784907480747492b052)) = box5674_15_gram131_run56 := by decide +kernel

private def box5674_15_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram131_run56.bind (run row5674Orientation.signs 3 0x70a9a0b870b8))).map Grid.toRows)
private def box5674_15_gram131_run64 : Option (Grid 12) := box5674_15_gram131_run64Rows.map Grid.ofRows
private theorem box5674_15_gram131_run64_eq : (box5674_15_gram131_run56.bind (run row5674Orientation.signs 3 0x70a9a0b870b8)) = box5674_15_gram131_run64 := by decide +kernel

private theorem box5674_15_gram131_run : box5674_15_gram130_left.bind (run row5674Orientation.signs 67 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693b293b0937093917390739063b9324391) = box5674_15_gram131_run64 :=
  run_from_eq row5674Orientation.signs 8 59 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693b293b0937093917390739063b9324391 box5674_15_gram131_run0_eq (run_from_eq row5674Orientation.signs 8 51 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693 box5674_15_gram131_run8_eq (run_from_eq row5674Orientation.signs 8 43 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095ba box5674_15_gram131_run16_eq (run_from_eq row5674Orientation.signs 8 35 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162 box5674_15_gram131_run24_eq (run_from_eq row5674Orientation.signs 8 27 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba box5674_15_gram131_run32_eq (run_from_eq row5674Orientation.signs 8 19 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b184 box5674_15_gram131_run40_eq (run_from_eq row5674Orientation.signs 8 11 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba box5674_15_gram131_run48_eq (run_from_eq row5674Orientation.signs 8 3 0x70a9a0b870b8b0a8a8b7b796b784907480747492b052 box5674_15_gram131_run56_eq (box5674_15_gram131_run64_eq))))))))

def box5674_15_gram131 : Tree 12 := .close 67 0x70a9a0b870b8b0a8a8b7b796b784907480747492b05280414031b9a0b43042304310421081ba74b8a8b750974097b796b39672b5b1848174b093b0524091b9a07590b43095ba74b8a0b75097ba96b3969173a063b162b052b9324391409175907290b43095baa697a3975097ba96b796b39671967693b293b0937093917390739063b9324391
private theorem box5674_15_gram131_checked : box5674_15_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram131_run (by decide +kernel)

private def box5674_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram130_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_15_gram132_run0 : Option (Grid 12) := box5674_15_gram132_run0Rows.map Grid.ofRows
private theorem box5674_15_gram132_run0_eq : (box5674_15_gram130_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_15_gram132_run0 := by decide +kernel

private theorem box5674_15_gram132_run : box5674_15_gram130_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_15_gram132_run0 :=
  box5674_15_gram132_run0_eq

def box5674_15_gram132 : Tree 12 := .close 1 0x9231
private theorem box5674_15_gram132_checked : box5674_15_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram132_run (by decide +kernel)

def box5674_15_gram130 : Tree 12 := .split 23 0xb052a691403150974391759095baba96b932b293a1739173b0739073506265a7a697a397b7967196907676917190 3 9 (-114486535375655) box5674_15_gram131 box5674_15_gram132
private theorem box5674_15_gram130_checked : box5674_15_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram130_run box5674_15_gram130_left_eq box5674_15_gram130_right_eq box5674_15_gram131_checked box5674_15_gram132_checked

def box5674_15_gram124 : Tree 12 := .split 4 0x76939063b9329321 7 9 (-52354182665582) box5674_15_gram125 box5674_15_gram130
private theorem box5674_15_gram124_checked : box5674_15_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram124_run box5674_15_gram124_left_eq box5674_15_gram124_right_eq box5674_15_gram125_checked box5674_15_gram130_checked

private theorem box5674_15_gram133_run : box5674_15_gram123_right.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram123_right :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram123_right

private def box5674_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram123_right 0 0 3 9 (-99191385489834) false).map Grid.toRows)
private def box5674_15_gram133_left : Option (Grid 12) := box5674_15_gram133_leftRows.map Grid.ofRows
private theorem box5674_15_gram133_left_eq : splitChild? row5674Orientation.signs box5674_15_gram123_right 0 0 3 9 (-99191385489834) false = box5674_15_gram133_left := by decide +kernel

private def box5674_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram123_right 0 0 3 9 (-99191385489834) true).map Grid.toRows)
private def box5674_15_gram133_right : Option (Grid 12) := box5674_15_gram133_rightRows.map Grid.ofRows
private theorem box5674_15_gram133_right_eq : splitChild? row5674Orientation.signs box5674_15_gram123_right 0 0 3 9 (-99191385489834) true = box5674_15_gram133_right := by decide +kernel

private def box5674_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram133_left.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063))).map Grid.toRows)
private def box5674_15_gram134_run0 : Option (Grid 12) := box5674_15_gram134_run0Rows.map Grid.ofRows
private theorem box5674_15_gram134_run0_eq : (box5674_15_gram133_left.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063)) = box5674_15_gram134_run0 := by decide +kernel

private theorem box5674_15_gram134_run : box5674_15_gram133_left.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063) = box5674_15_gram134_run0 :=
  box5674_15_gram134_run0_eq

private def box5674_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram134_run0 0 0 7 9 (-52354182665582) false).map Grid.toRows)
private def box5674_15_gram134_left : Option (Grid 12) := box5674_15_gram134_leftRows.map Grid.ofRows
private theorem box5674_15_gram134_left_eq : splitChild? row5674Orientation.signs box5674_15_gram134_run0 0 0 7 9 (-52354182665582) false = box5674_15_gram134_left := by decide +kernel

private def box5674_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram134_run0 0 0 7 9 (-52354182665582) true).map Grid.toRows)
private def box5674_15_gram134_right : Option (Grid 12) := box5674_15_gram134_rightRows.map Grid.ofRows
private theorem box5674_15_gram134_right_eq : splitChild? row5674Orientation.signs box5674_15_gram134_run0 0 0 7 9 (-52354182665582) true = box5674_15_gram134_right := by decide +kernel

private def box5674_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram134_left.bind (run row5674Orientation.signs 3 0xa697a3977693))).map Grid.toRows)
private def box5674_15_gram135_run0 : Option (Grid 12) := box5674_15_gram135_run0Rows.map Grid.ofRows
private theorem box5674_15_gram135_run0_eq : (box5674_15_gram134_left.bind (run row5674Orientation.signs 3 0xa697a3977693)) = box5674_15_gram135_run0 := by decide +kernel

private theorem box5674_15_gram135_run : box5674_15_gram134_left.bind (run row5674Orientation.signs 3 0xa697a3977693) = box5674_15_gram135_run0 :=
  box5674_15_gram135_run0_eq

private def box5674_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram135_run0 0 0 1 9 (89691261184942) false).map Grid.toRows)
private def box5674_15_gram135_left : Option (Grid 12) := box5674_15_gram135_leftRows.map Grid.ofRows
private theorem box5674_15_gram135_left_eq : splitChild? row5674Orientation.signs box5674_15_gram135_run0 0 0 1 9 (89691261184942) false = box5674_15_gram135_left := by decide +kernel

private def box5674_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram135_run0 0 0 1 9 (89691261184942) true).map Grid.toRows)
private def box5674_15_gram135_right : Option (Grid 12) := box5674_15_gram135_rightRows.map Grid.ofRows
private theorem box5674_15_gram135_right_eq : splitChild? row5674Orientation.signs box5674_15_gram135_run0 0 0 1 9 (89691261184942) true = box5674_15_gram135_right := by decide +kernel

private def box5674_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram135_left.bind (run row5674Orientation.signs 8 0x4021b4966492506242914230421065a743914091))).map Grid.toRows)
private def box5674_15_gram136_run0 : Option (Grid 12) := box5674_15_gram136_run0Rows.map Grid.ofRows
private theorem box5674_15_gram136_run0_eq : (box5674_15_gram135_left.bind (run row5674Orientation.signs 8 0x4021b4966492506242914230421065a743914091)) = box5674_15_gram136_run0 := by decide +kernel

private def box5674_15_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram136_run0.bind (run row5674Orientation.signs 2 0x4021b496))).map Grid.toRows)
private def box5674_15_gram136_run8 : Option (Grid 12) := box5674_15_gram136_run8Rows.map Grid.ofRows
private theorem box5674_15_gram136_run8_eq : (box5674_15_gram136_run0.bind (run row5674Orientation.signs 2 0x4021b496)) = box5674_15_gram136_run8 := by decide +kernel

private theorem box5674_15_gram136_run : box5674_15_gram135_left.bind (run row5674Orientation.signs 10 0x4021b4966492506242914230421065a743914091) = box5674_15_gram136_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x4021b4966492506242914230421065a743914091 box5674_15_gram136_run0_eq (box5674_15_gram136_run8_eq)

private def box5674_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram136_run8 0 0 3 9 (-114817286621560) false).map Grid.toRows)
private def box5674_15_gram136_left : Option (Grid 12) := box5674_15_gram136_leftRows.map Grid.ofRows
private theorem box5674_15_gram136_left_eq : splitChild? row5674Orientation.signs box5674_15_gram136_run8 0 0 3 9 (-114817286621560) false = box5674_15_gram136_left := by decide +kernel

private def box5674_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram136_run8 0 0 3 9 (-114817286621560) true).map Grid.toRows)
private def box5674_15_gram136_right : Option (Grid 12) := box5674_15_gram136_rightRows.map Grid.ofRows
private theorem box5674_15_gram136_right_eq : splitChild? row5674Orientation.signs box5674_15_gram136_run8 0 0 3 9 (-114817286621560) true = box5674_15_gram136_right := by decide +kernel

private def box5674_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram136_left.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796b3967693b29372939063b932b4324391))).map Grid.toRows)
private def box5674_15_gram137_run0 : Option (Grid 12) := box5674_15_gram137_run0Rows.map Grid.ofRows
private theorem box5674_15_gram137_run0_eq : (box5674_15_gram136_left.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796b3967693b29372939063b932b4324391)) = box5674_15_gram137_run0 := by decide +kernel

private def box5674_15_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram137_run0.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796))).map Grid.toRows)
private def box5674_15_gram137_run8 : Option (Grid 12) := box5674_15_gram137_run8Rows.map Grid.ofRows
private theorem box5674_15_gram137_run8_eq : (box5674_15_gram137_run0.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796)) = box5674_15_gram137_run8 := by decide +kernel

private def box5674_15_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram137_run8.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173))).map Grid.toRows)
private def box5674_15_gram137_run16 : Option (Grid 12) := box5674_15_gram137_run16Rows.map Grid.ofRows
private theorem box5674_15_gram137_run16_eq : (box5674_15_gram137_run8.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173)) = box5674_15_gram137_run16 := by decide +kernel

private def box5674_15_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram137_run16.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b84097))).map Grid.toRows)
private def box5674_15_gram137_run24 : Option (Grid 12) := box5674_15_gram137_run24Rows.map Grid.ofRows
private theorem box5674_15_gram137_run24_eq : (box5674_15_gram137_run16.bind (run row5674Orientation.signs 8 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b84097)) = box5674_15_gram137_run24 := by decide +kernel

private def box5674_15_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram137_run24.bind (run row5674Orientation.signs 7 0x429772a5a29572949274a2b3ba93))).map Grid.toRows)
private def box5674_15_gram137_run32 : Option (Grid 12) := box5674_15_gram137_run32Rows.map Grid.ofRows
private theorem box5674_15_gram137_run32_eq : (box5674_15_gram137_run24.bind (run row5674Orientation.signs 7 0x429772a5a29572949274a2b3ba93)) = box5674_15_gram137_run32 := by decide +kernel

private theorem box5674_15_gram137_run : box5674_15_gram136_left.bind (run row5674Orientation.signs 39 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796b3967693b29372939063b932b4324391) = box5674_15_gram137_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796b3967693b29372939063b932b4324391 box5674_15_gram137_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796 box5674_15_gram137_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173 box5674_15_gram137_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b84097 box5674_15_gram137_run24_eq (box5674_15_gram137_run32_eq))))

def box5674_15_gram137 : Tree 12 := .close 39 0x429772a5a29572949274a2b3ba93b932b2a175907490421095ba74b8409772a5a295b18481749074a2b3ba93a173716375907490b43074b8a39795b6b796b3967693b29372939063b932b4324391
private theorem box5674_15_gram137_checked : box5674_15_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram137_run (by decide +kernel)

private def box5674_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram136_right.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095baa397b3963296ba93b29392639063b932))).map Grid.toRows)
private def box5674_15_gram138_run0 : Option (Grid 12) := box5674_15_gram138_run0Rows.map Grid.ofRows
private theorem box5674_15_gram138_run0_eq : (box5674_15_gram136_right.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095baa397b3963296ba93b29392639063b932)) = box5674_15_gram138_run0 := by decide +kernel

private def box5674_15_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram138_run0.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095ba))).map Grid.toRows)
private def box5674_15_gram138_run8 : Option (Grid 12) := box5674_15_gram138_run8Rows.map Grid.ofRows
private theorem box5674_15_gram138_run8_eq : (box5674_15_gram138_run0.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095ba)) = box5674_15_gram138_run8 := by decide +kernel

private def box5674_15_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram138_run8.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b194a2b3ba93))).map Grid.toRows)
private def box5674_15_gram138_run16 : Option (Grid 12) := box5674_15_gram138_run16Rows.map Grid.ofRows
private theorem box5674_15_gram138_run16_eq : (box5674_15_gram138_run8.bind (run row5674Orientation.signs 8 0x62b1b26121303210329772a5a295b194a2b3ba93)) = box5674_15_gram138_run16 := by decide +kernel

private def box5674_15_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram138_run16.bind (run row5674Orientation.signs 2 0x62b1b261))).map Grid.toRows)
private def box5674_15_gram138_run24 : Option (Grid 12) := box5674_15_gram138_run24Rows.map Grid.ofRows
private theorem box5674_15_gram138_run24_eq : (box5674_15_gram138_run16.bind (run row5674Orientation.signs 2 0x62b1b261)) = box5674_15_gram138_run24 := by decide +kernel

private theorem box5674_15_gram138_run : box5674_15_gram136_right.bind (run row5674Orientation.signs 26 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095baa397b3963296ba93b29392639063b932) = box5674_15_gram138_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095baa397b3963296ba93b29392639063b932 box5674_15_gram138_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095ba box5674_15_gram138_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x62b1b26121303210329772a5a295b194a2b3ba93 box5674_15_gram138_run16_eq (box5674_15_gram138_run24_eq)))

def box5674_15_gram138 : Tree 12 := .close 26 0x62b1b26121303210329772a5a295b194a2b3ba93b29372939263b162b9327590213095baa397b3963296ba93b29392639063b932
private theorem box5674_15_gram138_checked : box5674_15_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram138_run (by decide +kernel)

def box5674_15_gram136 : Tree 12 := .split 10 0x4021b4966492506242914230421065a743914091 3 9 (-114817286621560) box5674_15_gram137 box5674_15_gram138
private theorem box5674_15_gram136_checked : box5674_15_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram136_run box5674_15_gram136_left_eq box5674_15_gram136_right_eq box5674_15_gram137_checked box5674_15_gram138_checked

private def box5674_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram135_right.bind (run row5674Orientation.signs 5 0xb162b430439140919261))).map Grid.toRows)
private def box5674_15_gram139_run0 : Option (Grid 12) := box5674_15_gram139_run0Rows.map Grid.ofRows
private theorem box5674_15_gram139_run0_eq : (box5674_15_gram135_right.bind (run row5674Orientation.signs 5 0xb162b430439140919261)) = box5674_15_gram139_run0 := by decide +kernel

private theorem box5674_15_gram139_run : box5674_15_gram135_right.bind (run row5674Orientation.signs 5 0xb162b430439140919261) = box5674_15_gram139_run0 :=
  box5674_15_gram139_run0_eq

private def box5674_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram139_run0 0 0 3 9 (-114817286621560) false).map Grid.toRows)
private def box5674_15_gram139_left : Option (Grid 12) := box5674_15_gram139_leftRows.map Grid.ofRows
private theorem box5674_15_gram139_left_eq : splitChild? row5674Orientation.signs box5674_15_gram139_run0 0 0 3 9 (-114817286621560) false = box5674_15_gram139_left := by decide +kernel

private def box5674_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram139_run0 0 0 3 9 (-114817286621560) true).map Grid.toRows)
private def box5674_15_gram139_right : Option (Grid 12) := box5674_15_gram139_rightRows.map Grid.ofRows
private theorem box5674_15_gram139_right_eq : splitChild? row5674Orientation.signs box5674_15_gram139_run0 0 0 3 9 (-114817286621560) true = box5674_15_gram139_right := by decide +kernel

private def box5674_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram139_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram140_run0 : Option (Grid 12) := box5674_15_gram140_run0Rows.map Grid.ofRows
private theorem box5674_15_gram140_run0_eq : (box5674_15_gram139_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram140_run0 := by decide +kernel

private theorem box5674_15_gram140_run : box5674_15_gram139_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram140_run0 :=
  box5674_15_gram140_run0_eq

def box5674_15_gram140 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram140_checked : box5674_15_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram140_run (by decide +kernel)

private def box5674_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram139_right.bind (run row5674Orientation.signs 8 0xb194b162b932b26121303296b194b2939263b932))).map Grid.toRows)
private def box5674_15_gram141_run0 : Option (Grid 12) := box5674_15_gram141_run0Rows.map Grid.ofRows
private theorem box5674_15_gram141_run0_eq : (box5674_15_gram139_right.bind (run row5674Orientation.signs 8 0xb194b162b932b26121303296b194b2939263b932)) = box5674_15_gram141_run0 := by decide +kernel

private def box5674_15_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram141_run0.bind (run row5674Orientation.signs 2 0xb194b162))).map Grid.toRows)
private def box5674_15_gram141_run8 : Option (Grid 12) := box5674_15_gram141_run8Rows.map Grid.ofRows
private theorem box5674_15_gram141_run8_eq : (box5674_15_gram141_run0.bind (run row5674Orientation.signs 2 0xb194b162)) = box5674_15_gram141_run8 := by decide +kernel

private theorem box5674_15_gram141_run : box5674_15_gram139_right.bind (run row5674Orientation.signs 10 0xb194b162b932b26121303296b194b2939263b932) = box5674_15_gram141_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xb194b162b932b26121303296b194b2939263b932 box5674_15_gram141_run0_eq (box5674_15_gram141_run8_eq)

def box5674_15_gram141 : Tree 12 := .close 10 0xb194b162b932b26121303296b194b2939263b932
private theorem box5674_15_gram141_checked : box5674_15_gram141.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram141_run (by decide +kernel)

def box5674_15_gram139 : Tree 12 := .split 5 0xb162b430439140919261 3 9 (-114817286621560) box5674_15_gram140 box5674_15_gram141
private theorem box5674_15_gram139_checked : box5674_15_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram139_run box5674_15_gram139_left_eq box5674_15_gram139_right_eq box5674_15_gram140_checked box5674_15_gram141_checked

def box5674_15_gram135 : Tree 12 := .split 3 0xa697a3977693 1 9 (89691261184942) box5674_15_gram136 box5674_15_gram139
private theorem box5674_15_gram135_checked : box5674_15_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram135_run box5674_15_gram135_left_eq box5674_15_gram135_right_eq box5674_15_gram136_checked box5674_15_gram139_checked

private def box5674_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram134_right.bind (run row5674Orientation.signs 6 0x7290a697a397b79676939073))).map Grid.toRows)
private def box5674_15_gram142_run0 : Option (Grid 12) := box5674_15_gram142_run0Rows.map Grid.ofRows
private theorem box5674_15_gram142_run0_eq : (box5674_15_gram134_right.bind (run row5674Orientation.signs 6 0x7290a697a397b79676939073)) = box5674_15_gram142_run0 := by decide +kernel

private theorem box5674_15_gram142_run : box5674_15_gram134_right.bind (run row5674Orientation.signs 6 0x7290a697a397b79676939073) = box5674_15_gram142_run0 :=
  box5674_15_gram142_run0_eq

private def box5674_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram142_run0 0 0 1 9 (89691261184942) false).map Grid.toRows)
private def box5674_15_gram142_left : Option (Grid 12) := box5674_15_gram142_leftRows.map Grid.ofRows
private theorem box5674_15_gram142_left_eq : splitChild? row5674Orientation.signs box5674_15_gram142_run0 0 0 1 9 (89691261184942) false = box5674_15_gram142_left := by decide +kernel

private def box5674_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram142_run0 0 0 1 9 (89691261184942) true).map Grid.toRows)
private def box5674_15_gram142_right : Option (Grid 12) := box5674_15_gram142_rightRows.map Grid.ofRows
private theorem box5674_15_gram142_right_eq : splitChild? row5674Orientation.signs box5674_15_gram142_run0 0 0 1 9 (89691261184942) true = box5674_15_gram142_right := by decide +kernel

private def box5674_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram142_left.bind (run row5674Orientation.signs 8 0x90744091904174b84097907440919041b430431040979074402174b8b496649242914230421043914091))).map Grid.toRows)
private def box5674_15_gram143_run0 : Option (Grid 12) := box5674_15_gram143_run0Rows.map Grid.ofRows
private theorem box5674_15_gram143_run0_eq : (box5674_15_gram142_left.bind (run row5674Orientation.signs 8 0x90744091904174b84097907440919041b430431040979074402174b8b496649242914230421043914091)) = box5674_15_gram143_run0 := by decide +kernel

private def box5674_15_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram143_run0.bind (run row5674Orientation.signs 8 0x90744091904174b84097907440919041b4304310409790744021))).map Grid.toRows)
private def box5674_15_gram143_run8 : Option (Grid 12) := box5674_15_gram143_run8Rows.map Grid.ofRows
private theorem box5674_15_gram143_run8_eq : (box5674_15_gram143_run0.bind (run row5674Orientation.signs 8 0x90744091904174b84097907440919041b4304310409790744021)) = box5674_15_gram143_run8 := by decide +kernel

private def box5674_15_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram143_run8.bind (run row5674Orientation.signs 5 0x90744091904174b84097))).map Grid.toRows)
private def box5674_15_gram143_run16 : Option (Grid 12) := box5674_15_gram143_run16Rows.map Grid.ofRows
private theorem box5674_15_gram143_run16_eq : (box5674_15_gram143_run8.bind (run row5674Orientation.signs 5 0x90744091904174b84097)) = box5674_15_gram143_run16 := by decide +kernel

private theorem box5674_15_gram143_run : box5674_15_gram142_left.bind (run row5674Orientation.signs 21 0x90744091904174b84097907440919041b430431040979074402174b8b496649242914230421043914091) = box5674_15_gram143_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x90744091904174b84097907440919041b430431040979074402174b8b496649242914230421043914091 box5674_15_gram143_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x90744091904174b84097907440919041b4304310409790744021 box5674_15_gram143_run8_eq (box5674_15_gram143_run16_eq))

def box5674_15_gram143 : Tree 12 := .close 21 0x90744091904174b84097907440919041b430431040979074402174b8b496649242914230421043914091
private theorem box5674_15_gram143_checked : box5674_15_gram143.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram142_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram143_run (by decide +kernel)

private def box5674_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram142_right.bind (run row5674Orientation.signs 8 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162b9324291b4304210a194439140919261))).map Grid.toRows)
private def box5674_15_gram144_run0 : Option (Grid 12) := box5674_15_gram144_run0Rows.map Grid.ofRows
private theorem box5674_15_gram144_run0_eq : (box5674_15_gram142_right.bind (run row5674Orientation.signs 8 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162b9324291b4304210a194439140919261)) = box5674_15_gram144_run0 := by decide +kernel

private def box5674_15_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram144_run0.bind (run row5674Orientation.signs 8 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162))).map Grid.toRows)
private def box5674_15_gram144_run8 : Option (Grid 12) := box5674_15_gram144_run8Rows.map Grid.ofRows
private theorem box5674_15_gram144_run8_eq : (box5674_15_gram144_run0.bind (run row5674Orientation.signs 8 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162)) = box5674_15_gram144_run8 := by decide +kernel

private def box5674_15_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram144_run8.bind (run row5674Orientation.signs 5 0x72a5a2957294a2b17590))).map Grid.toRows)
private def box5674_15_gram144_run16 : Option (Grid 12) := box5674_15_gram144_run16Rows.map Grid.ofRows
private theorem box5674_15_gram144_run16_eq : (box5674_15_gram144_run8.bind (run row5674Orientation.signs 5 0x72a5a2957294a2b17590)) = box5674_15_gram144_run16 := by decide +kernel

private theorem box5674_15_gram144_run : box5674_15_gram142_right.bind (run row5674Orientation.signs 21 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162b9324291b4304210a194439140919261) = box5674_15_gram144_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162b9324291b4304210a194439140919261 box5674_15_gram144_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162 box5674_15_gram144_run8_eq (box5674_15_gram144_run16_eq))

def box5674_15_gram144 : Tree 12 := .close 21 0x72a5a2957294a2b1759095ba74b8ba96b496b194a1b36492b162b9324291b4304210a194439140919261
private theorem box5674_15_gram144_checked : box5674_15_gram144.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram144_run (by decide +kernel)

def box5674_15_gram142 : Tree 12 := .split 6 0x7290a697a397b79676939073 1 9 (89691261184942) box5674_15_gram143 box5674_15_gram144
private theorem box5674_15_gram142_checked : box5674_15_gram142.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram142_run box5674_15_gram142_left_eq box5674_15_gram142_right_eq box5674_15_gram143_checked box5674_15_gram144_checked

def box5674_15_gram134 : Tree 12 := .split 5 0xb396b062b932b2939063 7 9 (-52354182665582) box5674_15_gram135 box5674_15_gram142
private theorem box5674_15_gram134_checked : box5674_15_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram134_run box5674_15_gram134_left_eq box5674_15_gram134_right_eq box5674_15_gram135_checked box5674_15_gram142_checked

private def box5674_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram133_right.bind (run row5674Orientation.signs 8 0xb095b9329321b2963296b2939263b932))).map Grid.toRows)
private def box5674_15_gram145_run0 : Option (Grid 12) := box5674_15_gram145_run0Rows.map Grid.ofRows
private theorem box5674_15_gram145_run0_eq : (box5674_15_gram133_right.bind (run row5674Orientation.signs 8 0xb095b9329321b2963296b2939263b932)) = box5674_15_gram145_run0 := by decide +kernel

private theorem box5674_15_gram145_run : box5674_15_gram133_right.bind (run row5674Orientation.signs 8 0xb095b9329321b2963296b2939263b932) = box5674_15_gram145_run0 :=
  box5674_15_gram145_run0_eq

def box5674_15_gram145 : Tree 12 := .close 8 0xb095b9329321b2963296b2939263b932
private theorem box5674_15_gram145_checked : box5674_15_gram145.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram145_run (by decide +kernel)

def box5674_15_gram133 : Tree 12 := .split 0 0x0 3 9 (-99191385489834) box5674_15_gram134 box5674_15_gram145
private theorem box5674_15_gram133_checked : box5674_15_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram133_run box5674_15_gram133_left_eq box5674_15_gram133_right_eq box5674_15_gram134_checked box5674_15_gram145_checked

def box5674_15_gram123 : Tree 12 := .split 0 0x0 1 9 (69752964774495) box5674_15_gram124 box5674_15_gram133
private theorem box5674_15_gram123_checked : box5674_15_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram123_run box5674_15_gram123_left_eq box5674_15_gram123_right_eq box5674_15_gram124_checked box5674_15_gram133_checked

def box5674_15_gram95 : Tree 12 := .split 13 0x3210603221303210213032105062603293212130321021303296 7 9 (-74831993377562) box5674_15_gram96 box5674_15_gram123
theorem box5674_15_gram95_checked : box5674_15_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram95_run box5674_15_gram95_left_eq box5674_15_gram95_right_eq box5674_15_gram96_checked box5674_15_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
