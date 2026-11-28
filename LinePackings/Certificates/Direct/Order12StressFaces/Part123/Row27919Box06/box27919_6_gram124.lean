module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram24_right.bind (run row27919Orientation.signs 6 0x3210213032103275b7539753))).map Grid.toRows)
private def box27919_6_gram124_run0 : Option (Grid 12) := box27919_6_gram124_run0Rows.map Grid.ofRows
private theorem box27919_6_gram124_run0_eq : (box27919_6_gram24_right.bind (run row27919Orientation.signs 6 0x3210213032103275b7539753)) = box27919_6_gram124_run0 := by decide +kernel

private theorem box27919_6_gram124_run : box27919_6_gram24_right.bind (run row27919Orientation.signs 6 0x3210213032103275b7539753) = box27919_6_gram124_run0 :=
  box27919_6_gram124_run0_eq

private def box27919_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram124_run0 0 0 1 7 (-66641564686245) false).map Grid.toRows)
private def box27919_6_gram124_left : Option (Grid 12) := box27919_6_gram124_leftRows.map Grid.ofRows
private theorem box27919_6_gram124_left_eq : splitChild? row27919Orientation.signs box27919_6_gram124_run0 0 0 1 7 (-66641564686245) false = box27919_6_gram124_left := by decide +kernel

private def box27919_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram124_run0 0 0 1 7 (-66641564686245) true).map Grid.toRows)
private def box27919_6_gram124_right : Option (Grid 12) := box27919_6_gram124_rightRows.map Grid.ofRows
private theorem box27919_6_gram124_right_eq : splitChild? row27919Orientation.signs box27919_6_gram124_run0 0 0 1 7 (-66641564686245) true = box27919_6_gram124_right := by decide +kernel

private def box27919_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram124_left.bind (run row27919Orientation.signs 15 0x21b6b175b253618261528132213032108273732121303210213082713271))).map Grid.toRows)
private def box27919_6_gram125_run0 : Option (Grid 12) := box27919_6_gram125_run0Rows.map Grid.ofRows
private theorem box27919_6_gram125_run0_eq : (box27919_6_gram124_left.bind (run row27919Orientation.signs 15 0x21b6b175b253618261528132213032108273732121303210213082713271)) = box27919_6_gram125_run0 := by decide +kernel

private theorem box27919_6_gram125_run : box27919_6_gram124_left.bind (run row27919Orientation.signs 15 0x21b6b175b253618261528132213032108273732121303210213082713271) = box27919_6_gram125_run0 :=
  box27919_6_gram125_run0_eq

def box27919_6_gram125 : Tree 12 := .close 15 0x21b6b175b253618261528132213032108273732121303210213082713271
private theorem box27919_6_gram125_checked : box27919_6_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram124_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram125_run (by decide +kernel)

private def box27919_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram124_right.bind (run row27919Orientation.signs 32 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154705497835043658254714371827152713271705140517321502121303210b7859875715497835043857154714371327121307154985354713271854171545471))).map Grid.toRows)
private def box27919_6_gram126_run0 : Option (Grid 12) := box27919_6_gram126_run0Rows.map Grid.ofRows
private theorem box27919_6_gram126_run0_eq : (box27919_6_gram124_right.bind (run row27919Orientation.signs 32 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154705497835043658254714371827152713271705140517321502121303210b7859875715497835043857154714371327121307154985354713271854171545471)) = box27919_6_gram126_run0 := by decide +kernel

private def box27919_6_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram126_run0.bind (run row27919Orientation.signs 32 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154))).map Grid.toRows)
private def box27919_6_gram126_run32 : Option (Grid 12) := box27919_6_gram126_run32Rows.map Grid.ofRows
private theorem box27919_6_gram126_run32_eq : (box27919_6_gram126_run0.bind (run row27919Orientation.signs 32 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154)) = box27919_6_gram126_run32 := by decide +kernel

private def box27919_6_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram126_run32.bind (run row27919Orientation.signs 4 0x6382827132716321))).map Grid.toRows)
private def box27919_6_gram126_run64 : Option (Grid 12) := box27919_6_gram126_run64Rows.map Grid.ofRows
private theorem box27919_6_gram126_run64_eq : (box27919_6_gram126_run32.bind (run row27919Orientation.signs 4 0x6382827132716321)) = box27919_6_gram126_run64 := by decide +kernel

private theorem box27919_6_gram126_run : box27919_6_gram124_right.bind (run row27919Orientation.signs 68 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154705497835043658254714371827152713271705140517321502121303210b7859875715497835043857154714371327121307154985354713271854171545471) = box27919_6_gram126_run64 :=
  run_from_eq row27919Orientation.signs 32 36 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154705497835043658254714371827152713271705140517321502121303210b7859875715497835043857154714371327121307154985354713271854171545471 box27919_6_gram126_run0_eq (run_from_eq row27919Orientation.signs 32 4 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154 box27919_6_gram126_run32_eq (box27919_6_gram126_run64_eq))

def box27919_6_gram126 : Tree 12 := .close 68 0x638282713271632121306320321060b5b0847154819398739173807350436582618270328571547143718271527132714051703173215021435021303210b097b475917561757154705497835043658254714371827152713271705140517321502121303210b7859875715497835043857154714371327121307154985354713271854171545471
private theorem box27919_6_gram126_checked : box27919_6_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram124_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram126_run (by decide +kernel)

def box27919_6_gram124 : Tree 12 := .split 6 0x3210213032103275b7539753 1 7 (-66641564686245) box27919_6_gram125 box27919_6_gram126
theorem box27919_6_gram124_checked : box27919_6_gram124.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram124_run box27919_6_gram124_left_eq box27919_6_gram124_right_eq box27919_6_gram125_checked box27919_6_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
