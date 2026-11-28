module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram73_right.bind (run row5674Orientation.signs 8 0x32106032213032102130532032102130321021303210506260322130321021303296))).map Grid.toRows)
private def box5674_9_gram119_run0 : Option (Grid 12) := box5674_9_gram119_run0Rows.map Grid.ofRows
private theorem box5674_9_gram119_run0_eq : (box5674_9_gram73_right.bind (run row5674Orientation.signs 8 0x32106032213032102130532032102130321021303210506260322130321021303296)) = box5674_9_gram119_run0 := by decide +kernel

private def box5674_9_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram119_run0.bind (run row5674Orientation.signs 8 0x321060322130321021305320321021303210))).map Grid.toRows)
private def box5674_9_gram119_run8 : Option (Grid 12) := box5674_9_gram119_run8Rows.map Grid.ofRows
private theorem box5674_9_gram119_run8_eq : (box5674_9_gram119_run0.bind (run row5674Orientation.signs 8 0x321060322130321021305320321021303210)) = box5674_9_gram119_run8 := by decide +kernel

private def box5674_9_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram119_run8.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_9_gram119_run16 : Option (Grid 12) := box5674_9_gram119_run16Rows.map Grid.ofRows
private theorem box5674_9_gram119_run16_eq : (box5674_9_gram119_run8.bind (run row5674Orientation.signs 1 0x3210)) = box5674_9_gram119_run16 := by decide +kernel

private theorem box5674_9_gram119_run : box5674_9_gram73_right.bind (run row5674Orientation.signs 17 0x32106032213032102130532032102130321021303210506260322130321021303296) = box5674_9_gram119_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x32106032213032102130532032102130321021303210506260322130321021303296 box5674_9_gram119_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x321060322130321021305320321021303210 box5674_9_gram119_run8_eq (box5674_9_gram119_run16_eq))

private def box5674_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram119_run16 0 0 7 9 (-69358615698396) false).map Grid.toRows)
private def box5674_9_gram119_left : Option (Grid 12) := box5674_9_gram119_leftRows.map Grid.ofRows
private theorem box5674_9_gram119_left_eq : splitChild? row5674Orientation.signs box5674_9_gram119_run16 0 0 7 9 (-69358615698396) false = box5674_9_gram119_left := by decide +kernel

private def box5674_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram119_run16 0 0 7 9 (-69358615698396) true).map Grid.toRows)
private def box5674_9_gram119_right : Option (Grid 12) := box5674_9_gram119_rightRows.map Grid.ofRows
private theorem box5674_9_gram119_right_eq : splitChild? row5674Orientation.signs box5674_9_gram119_run16 0 0 7 9 (-69358615698396) true = box5674_9_gram119_right := by decide +kernel

private theorem box5674_9_gram120_run : box5674_9_gram119_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram119_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram119_left

private def box5674_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram119_left 0 0 1 9 (71281485864787) false).map Grid.toRows)
private def box5674_9_gram120_left : Option (Grid 12) := box5674_9_gram120_leftRows.map Grid.ofRows
private theorem box5674_9_gram120_left_eq : splitChild? row5674Orientation.signs box5674_9_gram119_left 0 0 1 9 (71281485864787) false = box5674_9_gram120_left := by decide +kernel

private def box5674_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram119_left 0 0 1 9 (71281485864787) true).map Grid.toRows)
private def box5674_9_gram120_right : Option (Grid 12) := box5674_9_gram120_rightRows.map Grid.ofRows
private theorem box5674_9_gram120_right_eq : splitChild? row5674Orientation.signs box5674_9_gram119_left 0 0 1 9 (71281485864787) true = box5674_9_gram120_right := by decide +kernel

private def box5674_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram120_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937590a39795b6b396b932b29372939063932191329321))).map Grid.toRows)
private def box5674_9_gram121_run0 : Option (Grid 12) := box5674_9_gram121_run0Rows.map Grid.ofRows
private theorem box5674_9_gram121_run0_eq : (box5674_9_gram120_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937590a39795b6b396b932b29372939063932191329321)) = box5674_9_gram121_run0 := by decide +kernel

private def box5674_9_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram121_run0.bind (run row5674Orientation.signs 7 0x72a5a295a2b3ba937590a39795b6))).map Grid.toRows)
private def box5674_9_gram121_run8 : Option (Grid 12) := box5674_9_gram121_run8Rows.map Grid.ofRows
private theorem box5674_9_gram121_run8_eq : (box5674_9_gram121_run0.bind (run row5674Orientation.signs 7 0x72a5a295a2b3ba937590a39795b6)) = box5674_9_gram121_run8 := by decide +kernel

private theorem box5674_9_gram121_run : box5674_9_gram120_left.bind (run row5674Orientation.signs 15 0x72a5a295a2b3ba937590a39795b6b396b932b29372939063932191329321) = box5674_9_gram121_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a5a295a2b3ba937590a39795b6b396b932b29372939063932191329321 box5674_9_gram121_run0_eq (box5674_9_gram121_run8_eq)

private def box5674_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram121_run8 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5674_9_gram121_left : Option (Grid 12) := box5674_9_gram121_leftRows.map Grid.ofRows
private theorem box5674_9_gram121_left_eq : splitChild? row5674Orientation.signs box5674_9_gram121_run8 0 0 7 9 (-92379220116637) false = box5674_9_gram121_left := by decide +kernel

private def box5674_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram121_run8 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5674_9_gram121_right : Option (Grid 12) := box5674_9_gram121_rightRows.map Grid.ofRows
private theorem box5674_9_gram121_right_eq : splitChild? row5674Orientation.signs box5674_9_gram121_run8 0 0 7 9 (-92379220116637) true = box5674_9_gram121_right := by decide +kernel

private def box5674_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram121_left.bind (run row5674Orientation.signs 8 0x9372932121303210329772a575902130329772a595b3a2b3ba9353a7a397))).map Grid.toRows)
private def box5674_9_gram122_run0 : Option (Grid 12) := box5674_9_gram122_run0Rows.map Grid.ofRows
private theorem box5674_9_gram122_run0_eq : (box5674_9_gram121_left.bind (run row5674Orientation.signs 8 0x9372932121303210329772a575902130329772a595b3a2b3ba9353a7a397)) = box5674_9_gram122_run0 := by decide +kernel

private def box5674_9_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram122_run0.bind (run row5674Orientation.signs 7 0x9372932121303210329772a57590))).map Grid.toRows)
private def box5674_9_gram122_run8 : Option (Grid 12) := box5674_9_gram122_run8Rows.map Grid.ofRows
private theorem box5674_9_gram122_run8_eq : (box5674_9_gram122_run0.bind (run row5674Orientation.signs 7 0x9372932121303210329772a57590)) = box5674_9_gram122_run8 := by decide +kernel

private theorem box5674_9_gram122_run : box5674_9_gram121_left.bind (run row5674Orientation.signs 15 0x9372932121303210329772a575902130329772a595b3a2b3ba9353a7a397) = box5674_9_gram122_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x9372932121303210329772a575902130329772a595b3a2b3ba9353a7a397 box5674_9_gram122_run0_eq (box5674_9_gram122_run8_eq)

def box5674_9_gram122 : Tree 12 := .close 15 0x9372932121303210329772a575902130329772a595b3a2b3ba9353a7a397
private theorem box5674_9_gram122_checked : box5674_9_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram121_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram122_run (by decide +kernel)

private def box5674_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram121_right.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7a397a297509772a57293917371927590))).map Grid.toRows)
private def box5674_9_gram123_run0 : Option (Grid 12) := box5674_9_gram123_run0Rows.map Grid.ofRows
private theorem box5674_9_gram123_run0_eq : (box5674_9_gram121_right.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7a397a297509772a57293917371927590)) = box5674_9_gram123_run0 := by decide +kernel

private def box5674_9_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram123_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7))).map Grid.toRows)
private def box5674_9_gram123_run8 : Option (Grid 12) := box5674_9_gram123_run8Rows.map Grid.ofRows
private theorem box5674_9_gram123_run8_eq : (box5674_9_gram123_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7)) = box5674_9_gram123_run8 := by decide +kernel

private def box5674_9_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram123_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293b932932121305320a29732975097b39672a5))).map Grid.toRows)
private def box5674_9_gram123_run16 : Option (Grid 12) := box5674_9_gram123_run16Rows.map Grid.ofRows
private theorem box5674_9_gram123_run16_eq : (box5674_9_gram123_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b375937293b932932121305320a29732975097b39672a5)) = box5674_9_gram123_run16 := by decide +kernel

private def box5674_9_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram123_run16.bind (run row5674Orientation.signs 6 0x72a5a29595b375937293b932))).map Grid.toRows)
private def box5674_9_gram123_run24 : Option (Grid 12) := box5674_9_gram123_run24Rows.map Grid.ofRows
private theorem box5674_9_gram123_run24_eq : (box5674_9_gram123_run16.bind (run row5674Orientation.signs 6 0x72a5a29595b375937293b932)) = box5674_9_gram123_run24 := by decide +kernel

private theorem box5674_9_gram123_run : box5674_9_gram121_right.bind (run row5674Orientation.signs 30 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7a397a297509772a57293917371927590) = box5674_9_gram123_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7a397a297509772a57293917371927590 box5674_9_gram123_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7 box5674_9_gram123_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5a29595b375937293b932932121305320a29732975097b39672a5 box5674_9_gram123_run16_eq (box5674_9_gram123_run24_eq)))

def box5674_9_gram123 : Tree 12 := .close 30 0x72a5a29595b375937293b932932121305320a29732975097b39672a5a29595b372939072b9329321532053a7a397a297509772a57293917371927590
private theorem box5674_9_gram123_checked : box5674_9_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram121_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram123_run (by decide +kernel)

def box5674_9_gram121 : Tree 12 := .split 15 0x72a5a295a2b3ba937590a39795b6b396b932b29372939063932191329321 7 9 (-92379220116637) box5674_9_gram122 box5674_9_gram123
private theorem box5674_9_gram121_checked : box5674_9_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram120_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram121_run box5674_9_gram121_left_eq box5674_9_gram121_right_eq box5674_9_gram122_checked box5674_9_gram123_checked

private theorem box5674_9_gram124_run : box5674_9_gram120_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram120_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram120_right

private def box5674_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram120_right 0 0 3 9 (-96916327000649) false).map Grid.toRows)
private def box5674_9_gram124_left : Option (Grid 12) := box5674_9_gram124_leftRows.map Grid.ofRows
private theorem box5674_9_gram124_left_eq : splitChild? row5674Orientation.signs box5674_9_gram120_right 0 0 3 9 (-96916327000649) false = box5674_9_gram124_left := by decide +kernel

private def box5674_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram120_right 0 0 3 9 (-96916327000649) true).map Grid.toRows)
private def box5674_9_gram124_right : Option (Grid 12) := box5674_9_gram124_rightRows.map Grid.ofRows
private theorem box5674_9_gram124_right_eq : splitChild? row5674Orientation.signs box5674_9_gram120_right 0 0 3 9 (-96916327000649) true = box5674_9_gram124_right := by decide +kernel

private def box5674_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram124_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93759095b6b396b932a397b29372939063))).map Grid.toRows)
private def box5674_9_gram125_run0 : Option (Grid 12) := box5674_9_gram125_run0Rows.map Grid.ofRows
private theorem box5674_9_gram125_run0_eq : (box5674_9_gram124_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93759095b6b396b932a397b29372939063)) = box5674_9_gram125_run0 := by decide +kernel

private def box5674_9_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram125_run0.bind (run row5674Orientation.signs 3 0xa295a2b3ba93))).map Grid.toRows)
private def box5674_9_gram125_run8 : Option (Grid 12) := box5674_9_gram125_run8Rows.map Grid.ofRows
private theorem box5674_9_gram125_run8_eq : (box5674_9_gram125_run0.bind (run row5674Orientation.signs 3 0xa295a2b3ba93)) = box5674_9_gram125_run8 := by decide +kernel

private theorem box5674_9_gram125_run : box5674_9_gram124_left.bind (run row5674Orientation.signs 11 0xa295a2b3ba93759095b6b396b932a397b29372939063) = box5674_9_gram125_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xa295a2b3ba93759095b6b396b932a397b29372939063 box5674_9_gram125_run0_eq (box5674_9_gram125_run8_eq)

private def box5674_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram125_run8 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5674_9_gram125_left : Option (Grid 12) := box5674_9_gram125_leftRows.map Grid.ofRows
private theorem box5674_9_gram125_left_eq : splitChild? row5674Orientation.signs box5674_9_gram125_run8 0 0 7 9 (-92379220116637) false = box5674_9_gram125_left := by decide +kernel

private def box5674_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram125_run8 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5674_9_gram125_right : Option (Grid 12) := box5674_9_gram125_rightRows.map Grid.ofRows
private theorem box5674_9_gram125_right_eq : splitChild? row5674Orientation.signs box5674_9_gram125_run8 0 0 7 9 (-92379220116637) true = box5674_9_gram125_right := by decide +kernel

private def box5674_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram125_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b3a2b3ba9353a7a397))).map Grid.toRows)
private def box5674_9_gram126_run0 : Option (Grid 12) := box5674_9_gram126_run0Rows.map Grid.ofRows
private theorem box5674_9_gram126_run0_eq : (box5674_9_gram125_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b3a2b3ba9353a7a397)) = box5674_9_gram126_run0 := by decide +kernel

private def box5674_9_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram126_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a7))).map Grid.toRows)
private def box5674_9_gram126_run8 : Option (Grid 12) := box5674_9_gram126_run8Rows.map Grid.ofRows
private theorem box5674_9_gram126_run8_eq : (box5674_9_gram126_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a7)) = box5674_9_gram126_run8 := by decide +kernel

private def box5674_9_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram126_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a7))).map Grid.toRows)
private def box5674_9_gram126_run16 : Option (Grid 12) := box5674_9_gram126_run16Rows.map Grid.ofRows
private theorem box5674_9_gram126_run16_eq : (box5674_9_gram126_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a7)) = box5674_9_gram126_run16 := by decide +kernel

private def box5674_9_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram126_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5))).map Grid.toRows)
private def box5674_9_gram126_run24 : Option (Grid 12) := box5674_9_gram126_run24Rows.map Grid.ofRows
private theorem box5674_9_gram126_run24_eq : (box5674_9_gram126_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5)) = box5674_9_gram126_run24 := by decide +kernel

private def box5674_9_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram126_run24.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7))).map Grid.toRows)
private def box5674_9_gram126_run32 : Option (Grid 12) := box5674_9_gram126_run32Rows.map Grid.ofRows
private theorem box5674_9_gram126_run32_eq : (box5674_9_gram126_run24.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7)) = box5674_9_gram126_run32 := by decide +kernel

private def box5674_9_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram126_run32.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2937293927393727590))).map Grid.toRows)
private def box5674_9_gram126_run40 : Option (Grid 12) := box5674_9_gram126_run40Rows.map Grid.ofRows
private theorem box5674_9_gram126_run40_eq : (box5674_9_gram126_run32.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2937293927393727590)) = box5674_9_gram126_run40 := by decide +kernel

private def box5674_9_gram126_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram126_run40.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_9_gram126_run48 : Option (Grid 12) := box5674_9_gram126_run48Rows.map Grid.ofRows
private theorem box5674_9_gram126_run48_eq : (box5674_9_gram126_run40.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_9_gram126_run48 := by decide +kernel

private theorem box5674_9_gram126_run : box5674_9_gram125_left.bind (run row5674Orientation.signs 49 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b3a2b3ba9353a7a397) = box5674_9_gram126_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b3a2b3ba9353a7a397 box5674_9_gram126_run0_eq (run_from_eq row5674Orientation.signs 8 33 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a7 box5674_9_gram126_run8_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a7 box5674_9_gram126_run16_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5 box5674_9_gram126_run24_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7 box5674_9_gram126_run32_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595b3a2b3b2937293927393727590 box5674_9_gram126_run40_eq (box5674_9_gram126_run48_eq))))))

def box5674_9_gram126 : Tree 12 := .close 49 0x72a5a29595b3a2b3b29372939273937275905320321090639072b9326032213053a7329772a5a295759095b3907253a772a5a29595b3759053a795b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b3a2b3ba9353a7a397
private theorem box5674_9_gram126_checked : box5674_9_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram125_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram126_run (by decide +kernel)

private def box5674_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram125_right.bind (run row5674Orientation.signs 8 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5a29595b353a7a397a29772a572937590))).map Grid.toRows)
private def box5674_9_gram127_run0 : Option (Grid 12) := box5674_9_gram127_run0Rows.map Grid.ofRows
private theorem box5674_9_gram127_run0_eq : (box5674_9_gram125_right.bind (run row5674Orientation.signs 8 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5a29595b353a7a397a29772a572937590)) = box5674_9_gram127_run0 := by decide +kernel

private def box5674_9_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram127_run0.bind (run row5674Orientation.signs 8 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5))).map Grid.toRows)
private def box5674_9_gram127_run8 : Option (Grid 12) := box5674_9_gram127_run8Rows.map Grid.ofRows
private theorem box5674_9_gram127_run8_eq : (box5674_9_gram127_run0.bind (run row5674Orientation.signs 8 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5)) = box5674_9_gram127_run8 := by decide +kernel

private def box5674_9_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram127_run8.bind (run row5674Orientation.signs 8 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5))).map Grid.toRows)
private def box5674_9_gram127_run16 : Option (Grid 12) := box5674_9_gram127_run16Rows.map Grid.ofRows
private theorem box5674_9_gram127_run16_eq : (box5674_9_gram127_run8.bind (run row5674Orientation.signs 8 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5)) = box5674_9_gram127_run16 := by decide +kernel

private def box5674_9_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram127_run16.bind (run row5674Orientation.signs 7 0x71323210329772a5a29595b37293))).map Grid.toRows)
private def box5674_9_gram127_run24 : Option (Grid 12) := box5674_9_gram127_run24Rows.map Grid.ofRows
private theorem box5674_9_gram127_run24_eq : (box5674_9_gram127_run16.bind (run row5674Orientation.signs 7 0x71323210329772a5a29595b37293)) = box5674_9_gram127_run24 := by decide +kernel

private theorem box5674_9_gram127_run : box5674_9_gram125_right.bind (run row5674Orientation.signs 31 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5a29595b353a7a397a29772a572937590) = box5674_9_gram127_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5a29595b353a7a397a29772a572937590 box5674_9_gram127_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5 box5674_9_gram127_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5 box5674_9_gram127_run16_eq (box5674_9_gram127_run24_eq)))

def box5674_9_gram127 : Tree 12 := .close 31 0x71323210329772a5a29595b372937192b9327590213053a7a297329772a5a29595b3907275905320a297509772a5a29595b353a7a397a29772a572937590
private theorem box5674_9_gram127_checked : box5674_9_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram127_run (by decide +kernel)

def box5674_9_gram125 : Tree 12 := .split 11 0xa295a2b3ba93759095b6b396b932a397b29372939063 7 9 (-92379220116637) box5674_9_gram126 box5674_9_gram127
private theorem box5674_9_gram125_checked : box5674_9_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram124_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram125_run box5674_9_gram125_left_eq box5674_9_gram125_right_eq box5674_9_gram126_checked box5674_9_gram127_checked

private def box5674_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram124_right.bind (run row5674Orientation.signs 8 0x72a5a29595b37593a2937293926353b2b93293212130a39795b653963296b2939263b932))).map Grid.toRows)
private def box5674_9_gram128_run0 : Option (Grid 12) := box5674_9_gram128_run0Rows.map Grid.ofRows
private theorem box5674_9_gram128_run0_eq : (box5674_9_gram124_right.bind (run row5674Orientation.signs 8 0x72a5a29595b37593a2937293926353b2b93293212130a39795b653963296b2939263b932)) = box5674_9_gram128_run0 := by decide +kernel

private def box5674_9_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram128_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b37593a2937293926353b2b9329321))).map Grid.toRows)
private def box5674_9_gram128_run8 : Option (Grid 12) := box5674_9_gram128_run8Rows.map Grid.ofRows
private theorem box5674_9_gram128_run8_eq : (box5674_9_gram128_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b37593a2937293926353b2b9329321)) = box5674_9_gram128_run8 := by decide +kernel

private def box5674_9_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram128_run8.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_9_gram128_run16 : Option (Grid 12) := box5674_9_gram128_run16Rows.map Grid.ofRows
private theorem box5674_9_gram128_run16_eq : (box5674_9_gram128_run8.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_9_gram128_run16 := by decide +kernel

private theorem box5674_9_gram128_run : box5674_9_gram124_right.bind (run row5674Orientation.signs 18 0x72a5a29595b37593a2937293926353b2b93293212130a39795b653963296b2939263b932) = box5674_9_gram128_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x72a5a29595b37593a2937293926353b2b93293212130a39795b653963296b2939263b932 box5674_9_gram128_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a29595b37593a2937293926353b2b9329321 box5674_9_gram128_run8_eq (box5674_9_gram128_run16_eq))

def box5674_9_gram128 : Tree 12 := .close 18 0x72a5a29595b37593a2937293926353b2b93293212130a39795b653963296b2939263b932
private theorem box5674_9_gram128_checked : box5674_9_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram124_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram128_run (by decide +kernel)

def box5674_9_gram124 : Tree 12 := .split 0 0x0 3 9 (-96916327000649) box5674_9_gram125 box5674_9_gram128
private theorem box5674_9_gram124_checked : box5674_9_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram120_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram124_run box5674_9_gram124_left_eq box5674_9_gram124_right_eq box5674_9_gram125_checked box5674_9_gram128_checked

def box5674_9_gram120 : Tree 12 := .split 0 0x0 1 9 (71281485864787) box5674_9_gram121 box5674_9_gram124
private theorem box5674_9_gram120_checked : box5674_9_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram119_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram120_run box5674_9_gram120_left_eq box5674_9_gram120_right_eq box5674_9_gram121_checked box5674_9_gram124_checked

private theorem box5674_9_gram129_run : box5674_9_gram119_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram119_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram119_right

private def box5674_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram119_right 0 0 1 9 (71281485864787) false).map Grid.toRows)
private def box5674_9_gram129_left : Option (Grid 12) := box5674_9_gram129_leftRows.map Grid.ofRows
private theorem box5674_9_gram129_left_eq : splitChild? row5674Orientation.signs box5674_9_gram119_right 0 0 1 9 (71281485864787) false = box5674_9_gram129_left := by decide +kernel

private def box5674_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram119_right 0 0 1 9 (71281485864787) true).map Grid.toRows)
private def box5674_9_gram129_right : Option (Grid 12) := box5674_9_gram129_rightRows.map Grid.ofRows
private theorem box5674_9_gram129_right_eq : splitChild? row5674Orientation.signs box5674_9_gram119_right 0 0 1 9 (71281485864787) true = box5674_9_gram129_right := by decide +kernel

private def box5674_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram129_left.bind (run row5674Orientation.signs 8 0x65a75062759065a75062759065a795b6b396b93276919321a69771967693b2939073906391329321))).map Grid.toRows)
private def box5674_9_gram130_run0 : Option (Grid 12) := box5674_9_gram130_run0Rows.map Grid.ofRows
private theorem box5674_9_gram130_run0_eq : (box5674_9_gram129_left.bind (run row5674Orientation.signs 8 0x65a75062759065a75062759065a795b6b396b93276919321a69771967693b2939073906391329321)) = box5674_9_gram130_run0 := by decide +kernel

private def box5674_9_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram130_run0.bind (run row5674Orientation.signs 8 0x65a75062759065a75062759065a795b6b396b93276919321))).map Grid.toRows)
private def box5674_9_gram130_run8 : Option (Grid 12) := box5674_9_gram130_run8Rows.map Grid.ofRows
private theorem box5674_9_gram130_run8_eq : (box5674_9_gram130_run0.bind (run row5674Orientation.signs 8 0x65a75062759065a75062759065a795b6b396b93276919321)) = box5674_9_gram130_run8 := by decide +kernel

private def box5674_9_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram130_run8.bind (run row5674Orientation.signs 4 0x65a75062759065a7))).map Grid.toRows)
private def box5674_9_gram130_run16 : Option (Grid 12) := box5674_9_gram130_run16Rows.map Grid.ofRows
private theorem box5674_9_gram130_run16_eq : (box5674_9_gram130_run8.bind (run row5674Orientation.signs 4 0x65a75062759065a7)) = box5674_9_gram130_run16 := by decide +kernel

private theorem box5674_9_gram130_run : box5674_9_gram129_left.bind (run row5674Orientation.signs 20 0x65a75062759065a75062759065a795b6b396b93276919321a69771967693b2939073906391329321) = box5674_9_gram130_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x65a75062759065a75062759065a795b6b396b93276919321a69771967693b2939073906391329321 box5674_9_gram130_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x65a75062759065a75062759065a795b6b396b93276919321 box5674_9_gram130_run8_eq (box5674_9_gram130_run16_eq))

private def box5674_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram130_run16 0 0 7 9 (-46338011280155) false).map Grid.toRows)
private def box5674_9_gram130_left : Option (Grid 12) := box5674_9_gram130_leftRows.map Grid.ofRows
private theorem box5674_9_gram130_left_eq : splitChild? row5674Orientation.signs box5674_9_gram130_run16 0 0 7 9 (-46338011280155) false = box5674_9_gram130_left := by decide +kernel

private def box5674_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram130_run16 0 0 7 9 (-46338011280155) true).map Grid.toRows)
private def box5674_9_gram130_right : Option (Grid 12) := box5674_9_gram130_rightRows.map Grid.ofRows
private theorem box5674_9_gram130_right_eq : splitChild? row5674Orientation.signs box5674_9_gram130_run16 0 0 7 9 (-46338011280155) true = box5674_9_gram130_right := by decide +kernel

private def box5674_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram130_left.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7a697a397509771967693917350627590))).map Grid.toRows)
private def box5674_9_gram131_run0 : Option (Grid 12) := box5674_9_gram131_run0Rows.map Grid.ofRows
private theorem box5674_9_gram131_run0_eq : (box5674_9_gram130_left.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7a697a397509771967693917350627590)) = box5674_9_gram131_run0 := by decide +kernel

private def box5674_9_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run0.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7))).map Grid.toRows)
private def box5674_9_gram131_run8 : Option (Grid 12) := box5674_9_gram131_run8Rows.map Grid.ofRows
private theorem box5674_9_gram131_run8_eq : (box5674_9_gram131_run0.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7)) = box5674_9_gram131_run8 := by decide +kernel

private def box5674_9_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run8.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a1739173))).map Grid.toRows)
private def box5674_9_gram131_run16 : Option (Grid 12) := box5674_9_gram131_run16Rows.map Grid.ofRows
private theorem box5674_9_gram131_run16_eq : (box5674_9_gram131_run8.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a1739173)) = box5674_9_gram131_run16 := by decide +kernel

private def box5674_9_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run16.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7))).map Grid.toRows)
private def box5674_9_gram131_run24 : Option (Grid 12) := box5674_9_gram131_run24Rows.map Grid.ofRows
private theorem box5674_9_gram131_run24_eq : (box5674_9_gram131_run16.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7)) = box5674_9_gram131_run24 := by decide +kernel

private def box5674_9_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run24.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a1739073))).map Grid.toRows)
private def box5674_9_gram131_run32 : Option (Grid 12) := box5674_9_gram131_run32Rows.map Grid.ofRows
private theorem box5674_9_gram131_run32_eq : (box5674_9_gram131_run24.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a1739073)) = box5674_9_gram131_run32 := by decide +kernel

private def box5674_9_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run32.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097))).map Grid.toRows)
private def box5674_9_gram131_run40 : Option (Grid 12) := box5674_9_gram131_run40Rows.map Grid.ofRows
private theorem box5674_9_gram131_run40_eq : (box5674_9_gram131_run32.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097)) = box5674_9_gram131_run40 := by decide +kernel

private def box5674_9_gram131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run40.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291))).map Grid.toRows)
private def box5674_9_gram131_run48 : Option (Grid 12) := box5674_9_gram131_run48Rows.map Grid.ofRows
private theorem box5674_9_gram131_run48_eq : (box5674_9_gram131_run40.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291)) = box5674_9_gram131_run48 := by decide +kernel

private def box5674_9_gram131_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run48.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293))).map Grid.toRows)
private def box5674_9_gram131_run56 : Option (Grid 12) := box5674_9_gram131_run56Rows.map Grid.ofRows
private theorem box5674_9_gram131_run56_eq : (box5674_9_gram131_run48.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293)) = box5674_9_gram131_run56 := by decide +kernel

private def box5674_9_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run56.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297))).map Grid.toRows)
private def box5674_9_gram131_run64 : Option (Grid 12) := box5674_9_gram131_run64Rows.map Grid.ofRows
private theorem box5674_9_gram131_run64_eq : (box5674_9_gram131_run56.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297)) = box5674_9_gram131_run64 := by decide +kernel

private def box5674_9_gram131_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run64.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a291))).map Grid.toRows)
private def box5674_9_gram131_run72 : Option (Grid 12) := box5674_9_gram131_run72Rows.map Grid.ofRows
private theorem box5674_9_gram131_run72_eq : (box5674_9_gram131_run64.bind (run row5674Orientation.signs 8 0x7132723121303210329772a5a29595b3729371929572b932a291)) = box5674_9_gram131_run72 := by decide +kernel

private def box5674_9_gram131_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram131_run72.bind (run row5674Orientation.signs 5 0x71327231213032103297))).map Grid.toRows)
private def box5674_9_gram131_run80 : Option (Grid 12) := box5674_9_gram131_run80Rows.map Grid.ofRows
private theorem box5674_9_gram131_run80_eq : (box5674_9_gram131_run72.bind (run row5674Orientation.signs 5 0x71327231213032103297)) = box5674_9_gram131_run80 := by decide +kernel

private theorem box5674_9_gram131_run : box5674_9_gram130_left.bind (run row5674Orientation.signs 85 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7a697a397509771967693917350627590) = box5674_9_gram131_run80 :=
  run_from_eq row5674Orientation.signs 8 77 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7a697a397509771967693917350627590 box5674_9_gram131_run0_eq (run_from_eq row5674Orientation.signs 8 69 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7 box5674_9_gram131_run8_eq (run_from_eq row5674Orientation.signs 8 61 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a1739173 box5674_9_gram131_run16_eq (run_from_eq row5674Orientation.signs 8 53 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7 box5674_9_gram131_run24_eq (run_from_eq row5674Orientation.signs 8 45 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a1739073 box5674_9_gram131_run32_eq (run_from_eq row5674Orientation.signs 8 37 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097 box5674_9_gram131_run40_eq (run_from_eq row5674Orientation.signs 8 29 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291 box5674_9_gram131_run48_eq (run_from_eq row5674Orientation.signs 8 21 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293 box5674_9_gram131_run56_eq (run_from_eq row5674Orientation.signs 8 13 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297 box5674_9_gram131_run64_eq (run_from_eq row5674Orientation.signs 8 5 0x7132723121303210329772a5a29595b3729371929572b932a291 box5674_9_gram131_run72_eq (box5674_9_gram131_run80_eq))))))))))

def box5674_9_gram131 : Tree 12 := .close 85 0x7132723121303210329772a5a29595b3729371929572b932a2919321759021305320321053a7a3973297a1975097b39672a5a29595b3b2937293719391739073719290725062b932a291932175902130532065a753a732975097b39672a5a29595b376937293a173907390635062a29193217590532065a753a7a697a3975097b39695b37693a173917390739063506293217590532065a753a7a697a397509771967693917350627590
private theorem box5674_9_gram131_checked : box5674_9_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram130_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram131_run (by decide +kernel)

private def box5674_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram130_right.bind (run row5674Orientation.signs 8 0x9741749074b87196b4306197b073b06243914091b79671969176907690737691))).map Grid.toRows)
private def box5674_9_gram132_run0 : Option (Grid 12) := box5674_9_gram132_run0Rows.map Grid.ofRows
private theorem box5674_9_gram132_run0_eq : (box5674_9_gram130_right.bind (run row5674Orientation.signs 8 0x9741749074b87196b4306197b073b06243914091b79671969176907690737691)) = box5674_9_gram132_run0 := by decide +kernel

private def box5674_9_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram132_run0.bind (run row5674Orientation.signs 8 0x9741749074b87196b4306197b073b062))).map Grid.toRows)
private def box5674_9_gram132_run8 : Option (Grid 12) := box5674_9_gram132_run8Rows.map Grid.ofRows
private theorem box5674_9_gram132_run8_eq : (box5674_9_gram132_run0.bind (run row5674Orientation.signs 8 0x9741749074b87196b4306197b073b062)) = box5674_9_gram132_run8 := by decide +kernel

private theorem box5674_9_gram132_run : box5674_9_gram130_right.bind (run row5674Orientation.signs 16 0x9741749074b87196b4306197b073b06243914091b79671969176907690737691) = box5674_9_gram132_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x9741749074b87196b4306197b073b06243914091b79671969176907690737691 box5674_9_gram132_run0_eq (box5674_9_gram132_run8_eq)

def box5674_9_gram132 : Tree 12 := .close 16 0x9741749074b87196b4306197b073b06243914091b79671969176907690737691
private theorem box5674_9_gram132_checked : box5674_9_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram130_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram132_run (by decide +kernel)

def box5674_9_gram130 : Tree 12 := .split 20 0x65a75062759065a75062759065a795b6b396b93276919321a69771967693b2939073906391329321 7 9 (-46338011280155) box5674_9_gram131 box5674_9_gram132
private theorem box5674_9_gram130_checked : box5674_9_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram129_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram130_run box5674_9_gram130_left_eq box5674_9_gram130_right_eq box5674_9_gram131_checked box5674_9_gram132_checked

private def box5674_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram129_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_9_gram133_run0 : Option (Grid 12) := box5674_9_gram133_run0Rows.map Grid.ofRows
private theorem box5674_9_gram133_run0_eq : (box5674_9_gram129_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_9_gram133_run0 := by decide +kernel

private theorem box5674_9_gram133_run : box5674_9_gram129_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_9_gram133_run0 :=
  box5674_9_gram133_run0_eq

private def box5674_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram133_run0 0 0 3 9 (-96916327000649) false).map Grid.toRows)
private def box5674_9_gram133_left : Option (Grid 12) := box5674_9_gram133_leftRows.map Grid.ofRows
private theorem box5674_9_gram133_left_eq : splitChild? row5674Orientation.signs box5674_9_gram133_run0 0 0 3 9 (-96916327000649) false = box5674_9_gram133_left := by decide +kernel

private def box5674_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram133_run0 0 0 3 9 (-96916327000649) true).map Grid.toRows)
private def box5674_9_gram133_right : Option (Grid 12) := box5674_9_gram133_rightRows.map Grid.ofRows
private theorem box5674_9_gram133_right_eq : splitChild? row5674Orientation.signs box5674_9_gram133_run0 0 0 3 9 (-96916327000649) true = box5674_9_gram133_right := by decide +kernel

private def box5674_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram133_left.bind (run row5674Orientation.signs 6 0x42904210b9324091b2939063))).map Grid.toRows)
private def box5674_9_gram134_run0 : Option (Grid 12) := box5674_9_gram134_run0Rows.map Grid.ofRows
private theorem box5674_9_gram134_run0_eq : (box5674_9_gram133_left.bind (run row5674Orientation.signs 6 0x42904210b9324091b2939063)) = box5674_9_gram134_run0 := by decide +kernel

private theorem box5674_9_gram134_run : box5674_9_gram133_left.bind (run row5674Orientation.signs 6 0x42904210b9324091b2939063) = box5674_9_gram134_run0 :=
  box5674_9_gram134_run0_eq

private def box5674_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram134_run0 0 0 7 9 (-46338011280155) false).map Grid.toRows)
private def box5674_9_gram134_left : Option (Grid 12) := box5674_9_gram134_leftRows.map Grid.ofRows
private theorem box5674_9_gram134_left_eq : splitChild? row5674Orientation.signs box5674_9_gram134_run0 0 0 7 9 (-46338011280155) false = box5674_9_gram134_left := by decide +kernel

private def box5674_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram134_run0 0 0 7 9 (-46338011280155) true).map Grid.toRows)
private def box5674_9_gram134_right : Option (Grid 12) := box5674_9_gram134_rightRows.map Grid.ofRows
private theorem box5674_9_gram134_right_eq : splitChild? row5674Orientation.signs box5674_9_gram134_run0 0 0 7 9 (-46338011280155) true = box5674_9_gram134_right := by decide +kernel

private def box5674_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram134_left.bind (run row5674Orientation.signs 1 0x7693))).map Grid.toRows)
private def box5674_9_gram135_run0 : Option (Grid 12) := box5674_9_gram135_run0Rows.map Grid.ofRows
private theorem box5674_9_gram135_run0_eq : (box5674_9_gram134_left.bind (run row5674Orientation.signs 1 0x7693)) = box5674_9_gram135_run0 := by decide +kernel

private theorem box5674_9_gram135_run : box5674_9_gram134_left.bind (run row5674Orientation.signs 1 0x7693) = box5674_9_gram135_run0 :=
  box5674_9_gram135_run0_eq

private def box5674_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram135_run0 0 0 1 9 (89372355340958) false).map Grid.toRows)
private def box5674_9_gram135_left : Option (Grid 12) := box5674_9_gram135_leftRows.map Grid.ofRows
private theorem box5674_9_gram135_left_eq : splitChild? row5674Orientation.signs box5674_9_gram135_run0 0 0 1 9 (89372355340958) false = box5674_9_gram135_left := by decide +kernel

private def box5674_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram135_run0 0 0 1 9 (89372355340958) true).map Grid.toRows)
private def box5674_9_gram135_right : Option (Grid 12) := box5674_9_gram135_rightRows.map Grid.ofRows
private theorem box5674_9_gram135_right_eq : splitChild? row5674Orientation.signs box5674_9_gram135_run0 0 0 1 9 (89372355340958) true = box5674_9_gram135_right := by decide +kernel

private def box5674_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram135_left.bind (run row5674Orientation.signs 8 0x4210409721b67094b1848174907471924021749074b8b796b49672a5a295649242914091))).map Grid.toRows)
private def box5674_9_gram136_run0 : Option (Grid 12) := box5674_9_gram136_run0Rows.map Grid.ofRows
private theorem box5674_9_gram136_run0_eq : (box5674_9_gram135_left.bind (run row5674Orientation.signs 8 0x4210409721b67094b1848174907471924021749074b8b796b49672a5a295649242914091)) = box5674_9_gram136_run0 := by decide +kernel

private def box5674_9_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram136_run0.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481749074719240217490))).map Grid.toRows)
private def box5674_9_gram136_run8 : Option (Grid 12) := box5674_9_gram136_run8Rows.map Grid.ofRows
private theorem box5674_9_gram136_run8_eq : (box5674_9_gram136_run0.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481749074719240217490)) = box5674_9_gram136_run8 := by decide +kernel

private def box5674_9_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram136_run8.bind (run row5674Orientation.signs 2 0x42104097))).map Grid.toRows)
private def box5674_9_gram136_run16 : Option (Grid 12) := box5674_9_gram136_run16Rows.map Grid.ofRows
private theorem box5674_9_gram136_run16_eq : (box5674_9_gram136_run8.bind (run row5674Orientation.signs 2 0x42104097)) = box5674_9_gram136_run16 := by decide +kernel

private theorem box5674_9_gram136_run : box5674_9_gram135_left.bind (run row5674Orientation.signs 18 0x4210409721b67094b1848174907471924021749074b8b796b49672a5a295649242914091) = box5674_9_gram136_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x4210409721b67094b1848174907471924021749074b8b796b49672a5a295649242914091 box5674_9_gram136_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x4210409721b67094b18481749074719240217490 box5674_9_gram136_run8_eq (box5674_9_gram136_run16_eq))

def box5674_9_gram136 : Tree 12 := .close 18 0x4210409721b67094b1848174907471924021749074b8b796b49672a5a295649242914091
private theorem box5674_9_gram136_checked : box5674_9_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram135_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram136_run (by decide +kernel)

private def box5674_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram135_right.bind (run row5674Orientation.signs 7 0x7094402174b8b796b49664924291))).map Grid.toRows)
private def box5674_9_gram137_run0 : Option (Grid 12) := box5674_9_gram137_run0Rows.map Grid.ofRows
private theorem box5674_9_gram137_run0_eq : (box5674_9_gram135_right.bind (run row5674Orientation.signs 7 0x7094402174b8b796b49664924291)) = box5674_9_gram137_run0 := by decide +kernel

private theorem box5674_9_gram137_run : box5674_9_gram135_right.bind (run row5674Orientation.signs 7 0x7094402174b8b796b49664924291) = box5674_9_gram137_run0 :=
  box5674_9_gram137_run0_eq

def box5674_9_gram137 : Tree 12 := .close 7 0x7094402174b8b796b49664924291
private theorem box5674_9_gram137_checked : box5674_9_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram135_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram137_run (by decide +kernel)

def box5674_9_gram135 : Tree 12 := .split 1 0x7693 1 9 (89372355340958) box5674_9_gram136 box5674_9_gram137
private theorem box5674_9_gram135_checked : box5674_9_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram134_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram135_run box5674_9_gram135_left_eq box5674_9_gram135_right_eq box5674_9_gram136_checked box5674_9_gram137_checked

private def box5674_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram134_right.bind (run row5674Orientation.signs 8 0x7094402174b8b4966492429142904091b79676939073))).map Grid.toRows)
private def box5674_9_gram138_run0 : Option (Grid 12) := box5674_9_gram138_run0Rows.map Grid.ofRows
private theorem box5674_9_gram138_run0_eq : (box5674_9_gram134_right.bind (run row5674Orientation.signs 8 0x7094402174b8b4966492429142904091b79676939073)) = box5674_9_gram138_run0 := by decide +kernel

private def box5674_9_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram138_run0.bind (run row5674Orientation.signs 3 0x7094402174b8))).map Grid.toRows)
private def box5674_9_gram138_run8 : Option (Grid 12) := box5674_9_gram138_run8Rows.map Grid.ofRows
private theorem box5674_9_gram138_run8_eq : (box5674_9_gram138_run0.bind (run row5674Orientation.signs 3 0x7094402174b8)) = box5674_9_gram138_run8 := by decide +kernel

private theorem box5674_9_gram138_run : box5674_9_gram134_right.bind (run row5674Orientation.signs 11 0x7094402174b8b4966492429142904091b79676939073) = box5674_9_gram138_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x7094402174b8b4966492429142904091b79676939073 box5674_9_gram138_run0_eq (box5674_9_gram138_run8_eq)

def box5674_9_gram138 : Tree 12 := .close 11 0x7094402174b8b4966492429142904091b79676939073
private theorem box5674_9_gram138_checked : box5674_9_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram134_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram138_run (by decide +kernel)

def box5674_9_gram134 : Tree 12 := .split 6 0x42904210b9324091b2939063 7 9 (-46338011280155) box5674_9_gram135 box5674_9_gram138
private theorem box5674_9_gram134_checked : box5674_9_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram133_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram134_run box5674_9_gram134_left_eq box5674_9_gram134_right_eq box5674_9_gram135_checked box5674_9_gram138_checked

private def box5674_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram133_right.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b9326032932195b653963296b2939263b932))).map Grid.toRows)
private def box5674_9_gram139_run0 : Option (Grid 12) := box5674_9_gram139_run0Rows.map Grid.ofRows
private theorem box5674_9_gram139_run0_eq : (box5674_9_gram133_right.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b9326032932195b653963296b2939263b932)) = box5674_9_gram139_run0 := by decide +kernel

private def box5674_9_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram139_run0.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b932))).map Grid.toRows)
private def box5674_9_gram139_run8 : Option (Grid 12) := box5674_9_gram139_run8Rows.map Grid.ofRows
private theorem box5674_9_gram139_run8_eq : (box5674_9_gram139_run0.bind (run row5674Orientation.signs 8 0x605265b0509795b37593906353b2b0625062b932)) = box5674_9_gram139_run8 := by decide +kernel

private def box5674_9_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram139_run8.bind (run row5674Orientation.signs 2 0x605265b0))).map Grid.toRows)
private def box5674_9_gram139_run16 : Option (Grid 12) := box5674_9_gram139_run16Rows.map Grid.ofRows
private theorem box5674_9_gram139_run16_eq : (box5674_9_gram139_run8.bind (run row5674Orientation.signs 2 0x605265b0)) = box5674_9_gram139_run16 := by decide +kernel

private theorem box5674_9_gram139_run : box5674_9_gram133_right.bind (run row5674Orientation.signs 18 0x605265b0509795b37593906353b2b0625062b9326032932195b653963296b2939263b932) = box5674_9_gram139_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x605265b0509795b37593906353b2b0625062b9326032932195b653963296b2939263b932 box5674_9_gram139_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x605265b0509795b37593906353b2b0625062b932 box5674_9_gram139_run8_eq (box5674_9_gram139_run16_eq))

def box5674_9_gram139 : Tree 12 := .close 18 0x605265b0509795b37593906353b2b0625062b9326032932195b653963296b2939263b932
private theorem box5674_9_gram139_checked : box5674_9_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram133_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram139_run (by decide +kernel)

def box5674_9_gram133 : Tree 12 := .split 1 0x9321 3 9 (-96916327000649) box5674_9_gram134 box5674_9_gram139
private theorem box5674_9_gram133_checked : box5674_9_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram129_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram133_run box5674_9_gram133_left_eq box5674_9_gram133_right_eq box5674_9_gram134_checked box5674_9_gram139_checked

def box5674_9_gram129 : Tree 12 := .split 0 0x0 1 9 (71281485864787) box5674_9_gram130 box5674_9_gram133
private theorem box5674_9_gram129_checked : box5674_9_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram119_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram129_run box5674_9_gram129_left_eq box5674_9_gram129_right_eq box5674_9_gram130_checked box5674_9_gram133_checked

def box5674_9_gram119 : Tree 12 := .split 17 0x32106032213032102130532032102130321021303210506260322130321021303296 7 9 (-69358615698396) box5674_9_gram120 box5674_9_gram129
theorem box5674_9_gram119_checked : box5674_9_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram73_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram119_run box5674_9_gram119_left_eq box5674_9_gram119_right_eq box5674_9_gram120_checked box5674_9_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
