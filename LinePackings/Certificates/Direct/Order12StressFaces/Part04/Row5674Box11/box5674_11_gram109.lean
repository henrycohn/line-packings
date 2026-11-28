module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram65_right.bind (run row5674Orientation.signs 8 0x32106032213053203210213032102130321021303210213032105062603293212130321021303296))).map Grid.toRows)
private def box5674_11_gram109_run0 : Option (Grid 12) := box5674_11_gram109_run0Rows.map Grid.ofRows
private theorem box5674_11_gram109_run0_eq : (box5674_11_gram65_right.bind (run row5674Orientation.signs 8 0x32106032213053203210213032102130321021303210213032105062603293212130321021303296)) = box5674_11_gram109_run0 := by decide +kernel

private def box5674_11_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram109_run0.bind (run row5674Orientation.signs 8 0x321060322130532032102130321021303210213032102130))).map Grid.toRows)
private def box5674_11_gram109_run8 : Option (Grid 12) := box5674_11_gram109_run8Rows.map Grid.ofRows
private theorem box5674_11_gram109_run8_eq : (box5674_11_gram109_run0.bind (run row5674Orientation.signs 8 0x321060322130532032102130321021303210213032102130)) = box5674_11_gram109_run8 := by decide +kernel

private def box5674_11_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram109_run8.bind (run row5674Orientation.signs 4 0x3210603221305320))).map Grid.toRows)
private def box5674_11_gram109_run16 : Option (Grid 12) := box5674_11_gram109_run16Rows.map Grid.ofRows
private theorem box5674_11_gram109_run16_eq : (box5674_11_gram109_run8.bind (run row5674Orientation.signs 4 0x3210603221305320)) = box5674_11_gram109_run16 := by decide +kernel

private theorem box5674_11_gram109_run : box5674_11_gram65_right.bind (run row5674Orientation.signs 20 0x32106032213053203210213032102130321021303210213032105062603293212130321021303296) = box5674_11_gram109_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x32106032213053203210213032102130321021303210213032105062603293212130321021303296 box5674_11_gram109_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x321060322130532032102130321021303210213032102130 box5674_11_gram109_run8_eq (box5674_11_gram109_run16_eq))

private def box5674_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram109_run16 0 0 7 9 (-71177256309251) false).map Grid.toRows)
private def box5674_11_gram109_left : Option (Grid 12) := box5674_11_gram109_leftRows.map Grid.ofRows
private theorem box5674_11_gram109_left_eq : splitChild? row5674Orientation.signs box5674_11_gram109_run16 0 0 7 9 (-71177256309251) false = box5674_11_gram109_left := by decide +kernel

private def box5674_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram109_run16 0 0 7 9 (-71177256309251) true).map Grid.toRows)
private def box5674_11_gram109_right : Option (Grid 12) := box5674_11_gram109_rightRows.map Grid.ofRows
private theorem box5674_11_gram109_right_eq : splitChild? row5674Orientation.signs box5674_11_gram109_run16 0 0 7 9 (-71177256309251) true = box5674_11_gram109_right := by decide +kernel

private theorem box5674_11_gram110_run : box5674_11_gram109_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram109_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram109_left

private def box5674_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram109_left 0 0 1 9 (70696465386395) false).map Grid.toRows)
private def box5674_11_gram110_left : Option (Grid 12) := box5674_11_gram110_leftRows.map Grid.ofRows
private theorem box5674_11_gram110_left_eq : splitChild? row5674Orientation.signs box5674_11_gram109_left 0 0 1 9 (70696465386395) false = box5674_11_gram110_left := by decide +kernel

private def box5674_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram109_left 0 0 1 9 (70696465386395) true).map Grid.toRows)
private def box5674_11_gram110_right : Option (Grid 12) := box5674_11_gram110_rightRows.map Grid.ofRows
private theorem box5674_11_gram110_right_eq : splitChild? row5674Orientation.signs box5674_11_gram109_left 0 0 1 9 (70696465386395) true = box5674_11_gram110_right := by decide +kernel

private def box5674_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram110_left.bind (run row5674Orientation.signs 8 0x759095b6b396b932b29372939063932191329321))).map Grid.toRows)
private def box5674_11_gram111_run0 : Option (Grid 12) := box5674_11_gram111_run0Rows.map Grid.ofRows
private theorem box5674_11_gram111_run0_eq : (box5674_11_gram110_left.bind (run row5674Orientation.signs 8 0x759095b6b396b932b29372939063932191329321)) = box5674_11_gram111_run0 := by decide +kernel

private def box5674_11_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram111_run0.bind (run row5674Orientation.signs 2 0x759095b6))).map Grid.toRows)
private def box5674_11_gram111_run8 : Option (Grid 12) := box5674_11_gram111_run8Rows.map Grid.ofRows
private theorem box5674_11_gram111_run8_eq : (box5674_11_gram111_run0.bind (run row5674Orientation.signs 2 0x759095b6)) = box5674_11_gram111_run8 := by decide +kernel

private theorem box5674_11_gram111_run : box5674_11_gram110_left.bind (run row5674Orientation.signs 10 0x759095b6b396b932b29372939063932191329321) = box5674_11_gram111_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x759095b6b396b932b29372939063932191329321 box5674_11_gram111_run0_eq (box5674_11_gram111_run8_eq)

private def box5674_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram111_run8 0 0 7 9 (-94017899261327) false).map Grid.toRows)
private def box5674_11_gram111_left : Option (Grid 12) := box5674_11_gram111_leftRows.map Grid.ofRows
private theorem box5674_11_gram111_left_eq : splitChild? row5674Orientation.signs box5674_11_gram111_run8 0 0 7 9 (-94017899261327) false = box5674_11_gram111_left := by decide +kernel

private def box5674_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram111_run8 0 0 7 9 (-94017899261327) true).map Grid.toRows)
private def box5674_11_gram111_right : Option (Grid 12) := box5674_11_gram111_rightRows.map Grid.ofRows
private theorem box5674_11_gram111_right_eq : splitChild? row5674Orientation.signs box5674_11_gram111_run8 0 0 7 9 (-94017899261327) true = box5674_11_gram111_right := by decide +kernel

private def box5674_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram111_left.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b353a7759095b3a2b3ba9353a7a397))).map Grid.toRows)
private def box5674_11_gram112_run0 : Option (Grid 12) := box5674_11_gram112_run0Rows.map Grid.ofRows
private theorem box5674_11_gram112_run0_eq : (box5674_11_gram111_left.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b353a7759095b3a2b3ba9353a7a397)) = box5674_11_gram112_run0 := by decide +kernel

private def box5674_11_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run0.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a295))).map Grid.toRows)
private def box5674_11_gram112_run8 : Option (Grid 12) := box5674_11_gram112_run8Rows.map Grid.ofRows
private theorem box5674_11_gram112_run8_eq : (box5674_11_gram112_run0.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a295)) = box5674_11_gram112_run8 := by decide +kernel

private def box5674_11_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run8.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a590727590))).map Grid.toRows)
private def box5674_11_gram112_run16 : Option (Grid 12) := box5674_11_gram112_run16Rows.map Grid.ofRows
private theorem box5674_11_gram112_run16_eq : (box5674_11_gram112_run8.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a590727590)) = box5674_11_gram112_run16 := by decide +kernel

private def box5674_11_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run16.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5))).map Grid.toRows)
private def box5674_11_gram112_run24 : Option (Grid 12) := box5674_11_gram112_run24Rows.map Grid.ofRows
private theorem box5674_11_gram112_run24_eq : (box5674_11_gram112_run16.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5)) = box5674_11_gram112_run24 := by decide +kernel

private def box5674_11_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run24.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b9326032932175902130))).map Grid.toRows)
private def box5674_11_gram112_run32 : Option (Grid 12) := box5674_11_gram112_run32Rows.map Grid.ofRows
private theorem box5674_11_gram112_run32_eq : (box5674_11_gram112_run24.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b9326032932175902130)) = box5674_11_gram112_run32 := by decide +kernel

private def box5674_11_gram112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run32.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a295))).map Grid.toRows)
private def box5674_11_gram112_run40 : Option (Grid 12) := box5674_11_gram112_run40Rows.map Grid.ofRows
private theorem box5674_11_gram112_run40_eq : (box5674_11_gram112_run32.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a295)) = box5674_11_gram112_run40 := by decide +kernel

private def box5674_11_gram112_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run40.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b93260329321))).map Grid.toRows)
private def box5674_11_gram112_run48 : Option (Grid 12) := box5674_11_gram112_run48Rows.map Grid.ofRows
private theorem box5674_11_gram112_run48_eq : (box5674_11_gram112_run40.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b93260329321)) = box5674_11_gram112_run48 := by decide +kernel

private def box5674_11_gram112_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run48.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3))).map Grid.toRows)
private def box5674_11_gram112_run56 : Option (Grid 12) := box5674_11_gram112_run56Rows.map Grid.ofRows
private theorem box5674_11_gram112_run56_eq : (box5674_11_gram112_run48.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3)) = box5674_11_gram112_run56 := by decide +kernel

private def box5674_11_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run56.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320))).map Grid.toRows)
private def box5674_11_gram112_run64 : Option (Grid 12) := box5674_11_gram112_run64Rows.map Grid.ofRows
private theorem box5674_11_gram112_run64_eq : (box5674_11_gram112_run56.bind (run row5674Orientation.signs 8 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320)) = box5674_11_gram112_run64 := by decide +kernel

private def box5674_11_gram112_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_run64.bind (run row5674Orientation.signs 6 0x329772a5a29595b3a2b3ba93))).map Grid.toRows)
private def box5674_11_gram112_run72 : Option (Grid 12) := box5674_11_gram112_run72Rows.map Grid.ofRows
private theorem box5674_11_gram112_run72_eq : (box5674_11_gram112_run64.bind (run row5674Orientation.signs 6 0x329772a5a29595b3a2b3ba93)) = box5674_11_gram112_run72 := by decide +kernel

private theorem box5674_11_gram112_run : box5674_11_gram111_left.bind (run row5674Orientation.signs 78 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b353a7759095b3a2b3ba9353a7a397) = box5674_11_gram112_run72 :=
  run_from_eq row5674Orientation.signs 8 70 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b353a7759095b3a2b3ba9353a7a397 box5674_11_gram112_run0_eq (run_from_eq row5674Orientation.signs 8 62 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a295 box5674_11_gram112_run8_eq (run_from_eq row5674Orientation.signs 8 54 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a590727590 box5674_11_gram112_run16_eq (run_from_eq row5674Orientation.signs 8 46 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5 box5674_11_gram112_run24_eq (run_from_eq row5674Orientation.signs 8 38 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b9326032932175902130 box5674_11_gram112_run32_eq (run_from_eq row5674Orientation.signs 8 30 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a295 box5674_11_gram112_run40_eq (run_from_eq row5674Orientation.signs 8 22 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b93260329321 box5674_11_gram112_run48_eq (run_from_eq row5674Orientation.signs 8 14 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3 box5674_11_gram112_run56_eq (run_from_eq row5674Orientation.signs 8 6 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320 box5674_11_gram112_run64_eq (box5674_11_gram112_run72_eq)))))))))

private def box5674_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram112_run72 0 0 1 9 (54358140791394) false).map Grid.toRows)
private def box5674_11_gram112_left : Option (Grid 12) := box5674_11_gram112_leftRows.map Grid.ofRows
private theorem box5674_11_gram112_left_eq : splitChild? row5674Orientation.signs box5674_11_gram112_run72 0 0 1 9 (54358140791394) false = box5674_11_gram112_left := by decide +kernel

private def box5674_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram112_run72 0 0 1 9 (54358140791394) true).map Grid.toRows)
private def box5674_11_gram112_right : Option (Grid 12) := box5674_11_gram112_rightRows.map Grid.ofRows
private theorem box5674_11_gram112_right_eq : splitChild? row5674Orientation.signs box5674_11_gram112_run72 0 0 1 9 (54358140791394) true = box5674_11_gram112_right := by decide +kernel

private def box5674_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_left.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_11_gram113_run0 : Option (Grid 12) := box5674_11_gram113_run0Rows.map Grid.ofRows
private theorem box5674_11_gram113_run0_eq : (box5674_11_gram112_left.bind (run row5674Orientation.signs 1 0x9231)) = box5674_11_gram113_run0 := by decide +kernel

private theorem box5674_11_gram113_run : box5674_11_gram112_left.bind (run row5674Orientation.signs 1 0x9231) = box5674_11_gram113_run0 :=
  box5674_11_gram113_run0_eq

def box5674_11_gram113 : Tree 12 := .close 1 0x9231
private theorem box5674_11_gram113_checked : box5674_11_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram113_run (by decide +kernel)

private def box5674_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram112_right.bind (run row5674Orientation.signs 4 0x9372932121303210))).map Grid.toRows)
private def box5674_11_gram114_run0 : Option (Grid 12) := box5674_11_gram114_run0Rows.map Grid.ofRows
private theorem box5674_11_gram114_run0_eq : (box5674_11_gram112_right.bind (run row5674Orientation.signs 4 0x9372932121303210)) = box5674_11_gram114_run0 := by decide +kernel

private theorem box5674_11_gram114_run : box5674_11_gram112_right.bind (run row5674Orientation.signs 4 0x9372932121303210) = box5674_11_gram114_run0 :=
  box5674_11_gram114_run0_eq

def box5674_11_gram114 : Tree 12 := .close 4 0x9372932121303210
private theorem box5674_11_gram114_checked : box5674_11_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram112_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram114_run (by decide +kernel)

def box5674_11_gram112 : Tree 12 := .split 78 0x329772a5a29595b3a2b3ba93b29372939273b9329321759021305320321053a732975097b39672a5a29595b3a2b3ba93b29390639072b9326032932175902130321053a73297b39672a5a29595b390639072b932603293217590213053a7329772a595b39072759053a772a5a29595b39072759053a772a59072759072a5a29595b3907253a772a57590a29595b353a7759095b3a2b3ba9353a7a397 1 9 (54358140791394) box5674_11_gram113 box5674_11_gram114
private theorem box5674_11_gram112_checked : box5674_11_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram111_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram112_run box5674_11_gram112_left_eq box5674_11_gram112_right_eq box5674_11_gram113_checked box5674_11_gram114_checked

private def box5674_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram111_right.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93532053a7a39750977293917371927590))).map Grid.toRows)
private def box5674_11_gram115_run0 : Option (Grid 12) := box5674_11_gram115_run0Rows.map Grid.ofRows
private theorem box5674_11_gram115_run0_eq : (box5674_11_gram111_right.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93532053a7a39750977293917371927590)) = box5674_11_gram115_run0 := by decide +kernel

private def box5674_11_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram115_run0.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93))).map Grid.toRows)
private def box5674_11_gram115_run8 : Option (Grid 12) := box5674_11_gram115_run8Rows.map Grid.ofRows
private theorem box5674_11_gram115_run8_eq : (box5674_11_gram115_run0.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93)) = box5674_11_gram115_run8 := by decide +kernel

private def box5674_11_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram115_run8.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b3907293217590))).map Grid.toRows)
private def box5674_11_gram115_run16 : Option (Grid 12) := box5674_11_gram115_run16Rows.map Grid.ofRows
private theorem box5674_11_gram115_run16_eq : (box5674_11_gram115_run8.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b3907293217590)) = box5674_11_gram115_run16 := by decide +kernel

private def box5674_11_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram115_run16.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a297))).map Grid.toRows)
private def box5674_11_gram115_run24 : Option (Grid 12) := box5674_11_gram115_run24Rows.map Grid.ofRows
private theorem box5674_11_gram115_run24_eq : (box5674_11_gram115_run16.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a297)) = box5674_11_gram115_run24 := by decide +kernel

private def box5674_11_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram115_run24.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b3))).map Grid.toRows)
private def box5674_11_gram115_run32 : Option (Grid 12) := box5674_11_gram115_run32Rows.map Grid.ofRows
private theorem box5674_11_gram115_run32_eq : (box5674_11_gram115_run24.bind (run row5674Orientation.signs 8 0x93729732932121303210329772a5a29595b3)) = box5674_11_gram115_run32 := by decide +kernel

private def box5674_11_gram115_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram115_run32.bind (run row5674Orientation.signs 1 0x9372))).map Grid.toRows)
private def box5674_11_gram115_run40 : Option (Grid 12) := box5674_11_gram115_run40Rows.map Grid.ofRows
private theorem box5674_11_gram115_run40_eq : (box5674_11_gram115_run32.bind (run row5674Orientation.signs 1 0x9372)) = box5674_11_gram115_run40 := by decide +kernel

private theorem box5674_11_gram115_run : box5674_11_gram111_right.bind (run row5674Orientation.signs 41 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93532053a7a39750977293917371927590) = box5674_11_gram115_run40 :=
  run_from_eq row5674Orientation.signs 8 33 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93532053a7a39750977293917371927590 box5674_11_gram115_run0_eq (run_from_eq row5674Orientation.signs 8 25 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93 box5674_11_gram115_run8_eq (run_from_eq row5674Orientation.signs 8 17 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b3907293217590 box5674_11_gram115_run16_eq (run_from_eq row5674Orientation.signs 8 9 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a297 box5674_11_gram115_run24_eq (run_from_eq row5674Orientation.signs 8 1 0x93729732932121303210329772a5a29595b3 box5674_11_gram115_run32_eq (box5674_11_gram115_run40_eq)))))

def box5674_11_gram115 : Tree 12 := .close 41 0x93729732932121303210329772a5a29595b37593729353b293212130532053a7a2973297509772a5a29595b39072932175905320a297509772a5a29595b3a2b3ba93532053a7a39750977293917371927590
private theorem box5674_11_gram115_checked : box5674_11_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram111_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram115_run (by decide +kernel)

def box5674_11_gram111 : Tree 12 := .split 10 0x759095b6b396b932b29372939063932191329321 7 9 (-94017899261327) box5674_11_gram112 box5674_11_gram115
private theorem box5674_11_gram111_checked : box5674_11_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram110_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram111_run box5674_11_gram111_left_eq box5674_11_gram111_right_eq box5674_11_gram112_checked box5674_11_gram115_checked

private def box5674_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram110_right.bind (run row5674Orientation.signs 1 0xa194))).map Grid.toRows)
private def box5674_11_gram116_run0 : Option (Grid 12) := box5674_11_gram116_run0Rows.map Grid.ofRows
private theorem box5674_11_gram116_run0_eq : (box5674_11_gram110_right.bind (run row5674Orientation.signs 1 0xa194)) = box5674_11_gram116_run0 := by decide +kernel

private theorem box5674_11_gram116_run : box5674_11_gram110_right.bind (run row5674Orientation.signs 1 0xa194) = box5674_11_gram116_run0 :=
  box5674_11_gram116_run0_eq

private def box5674_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram116_run0 0 0 3 9 (-97287158589098) false).map Grid.toRows)
private def box5674_11_gram116_left : Option (Grid 12) := box5674_11_gram116_leftRows.map Grid.ofRows
private theorem box5674_11_gram116_left_eq : splitChild? row5674Orientation.signs box5674_11_gram116_run0 0 0 3 9 (-97287158589098) false = box5674_11_gram116_left := by decide +kernel

private def box5674_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram116_run0 0 0 3 9 (-97287158589098) true).map Grid.toRows)
private def box5674_11_gram116_right : Option (Grid 12) := box5674_11_gram116_rightRows.map Grid.ofRows
private theorem box5674_11_gram116_right_eq : splitChild? row5674Orientation.signs box5674_11_gram116_run0 0 0 3 9 (-97287158589098) true = box5674_11_gram116_right := by decide +kernel

private def box5674_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram116_left.bind (run row5674Orientation.signs 8 0xa2954290b43095b6b396b162b062b9324091b29390634391))).map Grid.toRows)
private def box5674_11_gram117_run0 : Option (Grid 12) := box5674_11_gram117_run0Rows.map Grid.ofRows
private theorem box5674_11_gram117_run0_eq : (box5674_11_gram116_left.bind (run row5674Orientation.signs 8 0xa2954290b43095b6b396b162b062b9324091b29390634391)) = box5674_11_gram117_run0 := by decide +kernel

private def box5674_11_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram117_run0.bind (run row5674Orientation.signs 4 0xa2954290b43095b6))).map Grid.toRows)
private def box5674_11_gram117_run8 : Option (Grid 12) := box5674_11_gram117_run8Rows.map Grid.ofRows
private theorem box5674_11_gram117_run8_eq : (box5674_11_gram117_run0.bind (run row5674Orientation.signs 4 0xa2954290b43095b6)) = box5674_11_gram117_run8 := by decide +kernel

private theorem box5674_11_gram117_run : box5674_11_gram116_left.bind (run row5674Orientation.signs 12 0xa2954290b43095b6b396b162b062b9324091b29390634391) = box5674_11_gram117_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xa2954290b43095b6b396b162b062b9324091b29390634391 box5674_11_gram117_run0_eq (box5674_11_gram117_run8_eq)

private def box5674_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram117_run8 0 0 7 9 (-94017899261327) false).map Grid.toRows)
private def box5674_11_gram117_left : Option (Grid 12) := box5674_11_gram117_leftRows.map Grid.ofRows
private theorem box5674_11_gram117_left_eq : splitChild? row5674Orientation.signs box5674_11_gram117_run8 0 0 7 9 (-94017899261327) false = box5674_11_gram117_left := by decide +kernel

private def box5674_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram117_run8 0 0 7 9 (-94017899261327) true).map Grid.toRows)
private def box5674_11_gram117_right : Option (Grid 12) := box5674_11_gram117_rightRows.map Grid.ofRows
private theorem box5674_11_gram117_right_eq : splitChild? row5674Orientation.signs box5674_11_gram117_run8 0 0 7 9 (-94017899261327) true = box5674_11_gram117_right := by decide +kernel

private def box5674_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram117_left.bind (run row5674Orientation.signs 6 0xb194b470a397b79676937490))).map Grid.toRows)
private def box5674_11_gram118_run0 : Option (Grid 12) := box5674_11_gram118_run0Rows.map Grid.ofRows
private theorem box5674_11_gram118_run0_eq : (box5674_11_gram117_left.bind (run row5674Orientation.signs 6 0xb194b470a397b79676937490)) = box5674_11_gram118_run0 := by decide +kernel

private theorem box5674_11_gram118_run : box5674_11_gram117_left.bind (run row5674Orientation.signs 6 0xb194b470a397b79676937490) = box5674_11_gram118_run0 :=
  box5674_11_gram118_run0_eq

private def box5674_11_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram118_run0 0 0 1 9 (89441111009930) false).map Grid.toRows)
private def box5674_11_gram118_left : Option (Grid 12) := box5674_11_gram118_leftRows.map Grid.ofRows
private theorem box5674_11_gram118_left_eq : splitChild? row5674Orientation.signs box5674_11_gram118_run0 0 0 1 9 (89441111009930) false = box5674_11_gram118_left := by decide +kernel

private def box5674_11_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram118_run0 0 0 1 9 (89441111009930) true).map Grid.toRows)
private def box5674_11_gram118_right : Option (Grid 12) := box5674_11_gram118_rightRows.map Grid.ofRows
private theorem box5674_11_gram118_right_eq : splitChild? row5674Orientation.signs box5674_11_gram118_run0 0 0 1 9 (89441111009930) true = box5674_11_gram118_right := by decide +kernel

private def box5674_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram118_left.bind (run row5674Orientation.signs 3 0x53a7a1b37590))).map Grid.toRows)
private def box5674_11_gram119_run0 : Option (Grid 12) := box5674_11_gram119_run0Rows.map Grid.ofRows
private theorem box5674_11_gram119_run0_eq : (box5674_11_gram118_left.bind (run row5674Orientation.signs 3 0x53a7a1b37590)) = box5674_11_gram119_run0 := by decide +kernel

private theorem box5674_11_gram119_run : box5674_11_gram118_left.bind (run row5674Orientation.signs 3 0x53a7a1b37590) = box5674_11_gram119_run0 :=
  box5674_11_gram119_run0_eq

private def box5674_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram119_run0 0 0 3 9 (-113262394525119) false).map Grid.toRows)
private def box5674_11_gram119_left : Option (Grid 12) := box5674_11_gram119_leftRows.map Grid.ofRows
private theorem box5674_11_gram119_left_eq : splitChild? row5674Orientation.signs box5674_11_gram119_run0 0 0 3 9 (-113262394525119) false = box5674_11_gram119_left := by decide +kernel

private def box5674_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram119_run0 0 0 3 9 (-113262394525119) true).map Grid.toRows)
private def box5674_11_gram119_right : Option (Grid 12) := box5674_11_gram119_rightRows.map Grid.ofRows
private theorem box5674_11_gram119_right_eq : splitChild? row5674Orientation.signs box5674_11_gram119_run0 0 0 3 9 (-113262394525119) true = box5674_11_gram119_right := by decide +kernel

private def box5674_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram119_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095bab396a2b3ba9372939063))).map Grid.toRows)
private def box5674_11_gram120_run0 : Option (Grid 12) := box5674_11_gram120_run0Rows.map Grid.ofRows
private theorem box5674_11_gram120_run0_eq : (box5674_11_gram119_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095bab396a2b3ba9372939063)) = box5674_11_gram120_run0 := by decide +kernel

private def box5674_11_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram120_run0.bind (run row5674Orientation.signs 7 0x72a5a29595b3a2b3b2a3b3a2ba32))).map Grid.toRows)
private def box5674_11_gram120_run8 : Option (Grid 12) := box5674_11_gram120_run8Rows.map Grid.ofRows
private theorem box5674_11_gram120_run8_eq : (box5674_11_gram120_run0.bind (run row5674Orientation.signs 7 0x72a5a29595b3a2b3b2a3b3a2ba32)) = box5674_11_gram120_run8 := by decide +kernel

private theorem box5674_11_gram120_run : box5674_11_gram119_left.bind (run row5674Orientation.signs 15 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095bab396a2b3ba9372939063) = box5674_11_gram120_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095bab396a2b3ba9372939063 box5674_11_gram120_run0_eq (box5674_11_gram120_run8_eq)

def box5674_11_gram120 : Tree 12 := .close 15 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095bab396a2b3ba9372939063
private theorem box5674_11_gram120_checked : box5674_11_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram119_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram120_run (by decide +kernel)

private def box5674_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram119_right.bind (run row5674Orientation.signs 8 0xa1b2ba32a132b2612130a3973296a295b19495b3a2b3ba93b2939263b932))).map Grid.toRows)
private def box5674_11_gram121_run0 : Option (Grid 12) := box5674_11_gram121_run0Rows.map Grid.ofRows
private theorem box5674_11_gram121_run0_eq : (box5674_11_gram119_right.bind (run row5674Orientation.signs 8 0xa1b2ba32a132b2612130a3973296a295b19495b3a2b3ba93b2939263b932)) = box5674_11_gram121_run0 := by decide +kernel

private def box5674_11_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram121_run0.bind (run row5674Orientation.signs 7 0xa1b2ba32a132b2612130a3973296))).map Grid.toRows)
private def box5674_11_gram121_run8 : Option (Grid 12) := box5674_11_gram121_run8Rows.map Grid.ofRows
private theorem box5674_11_gram121_run8_eq : (box5674_11_gram121_run0.bind (run row5674Orientation.signs 7 0xa1b2ba32a132b2612130a3973296)) = box5674_11_gram121_run8 := by decide +kernel

private theorem box5674_11_gram121_run : box5674_11_gram119_right.bind (run row5674Orientation.signs 15 0xa1b2ba32a132b2612130a3973296a295b19495b3a2b3ba93b2939263b932) = box5674_11_gram121_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xa1b2ba32a132b2612130a3973296a295b19495b3a2b3ba93b2939263b932 box5674_11_gram121_run0_eq (box5674_11_gram121_run8_eq)

def box5674_11_gram121 : Tree 12 := .close 15 0xa1b2ba32a132b2612130a3973296a295b19495b3a2b3ba93b2939263b932
private theorem box5674_11_gram121_checked : box5674_11_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram119_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram121_run (by decide +kernel)

def box5674_11_gram119 : Tree 12 := .split 3 0x53a7a1b37590 3 9 (-113262394525119) box5674_11_gram120 box5674_11_gram121
private theorem box5674_11_gram119_checked : box5674_11_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram118_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram119_run box5674_11_gram119_left_eq box5674_11_gram119_right_eq box5674_11_gram120_checked box5674_11_gram121_checked

private def box5674_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram118_right.bind (run row5674Orientation.signs 8 0x321021b6b194b941b496b1946492b932b29142919261))).map Grid.toRows)
private def box5674_11_gram122_run0 : Option (Grid 12) := box5674_11_gram122_run0Rows.map Grid.ofRows
private theorem box5674_11_gram122_run0_eq : (box5674_11_gram118_right.bind (run row5674Orientation.signs 8 0x321021b6b194b941b496b1946492b932b29142919261)) = box5674_11_gram122_run0 := by decide +kernel

private def box5674_11_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram122_run0.bind (run row5674Orientation.signs 3 0x321021b6b194))).map Grid.toRows)
private def box5674_11_gram122_run8 : Option (Grid 12) := box5674_11_gram122_run8Rows.map Grid.ofRows
private theorem box5674_11_gram122_run8_eq : (box5674_11_gram122_run0.bind (run row5674Orientation.signs 3 0x321021b6b194)) = box5674_11_gram122_run8 := by decide +kernel

private theorem box5674_11_gram122_run : box5674_11_gram118_right.bind (run row5674Orientation.signs 11 0x321021b6b194b941b496b1946492b932b29142919261) = box5674_11_gram122_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x321021b6b194b941b496b1946492b932b29142919261 box5674_11_gram122_run0_eq (box5674_11_gram122_run8_eq)

def box5674_11_gram122 : Tree 12 := .close 11 0x321021b6b194b941b496b1946492b932b29142919261
private theorem box5674_11_gram122_checked : box5674_11_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram118_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram122_run (by decide +kernel)

def box5674_11_gram118 : Tree 12 := .split 6 0xb194b470a397b79676937490 1 9 (89441111009930) box5674_11_gram119 box5674_11_gram122
private theorem box5674_11_gram118_checked : box5674_11_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram117_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram118_run box5674_11_gram118_left_eq box5674_11_gram118_right_eq box5674_11_gram119_checked box5674_11_gram122_checked

private def box5674_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram117_right.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a29772a5a29772a5a2b3ba93a39772937590))).map Grid.toRows)
private def box5674_11_gram123_run0 : Option (Grid 12) := box5674_11_gram123_run0Rows.map Grid.ofRows
private theorem box5674_11_gram123_run0_eq : (box5674_11_gram117_right.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a29772a5a29772a5a2b3ba93a39772937590)) = box5674_11_gram123_run0 := by decide +kernel

private def box5674_11_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram123_run0.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a297))).map Grid.toRows)
private def box5674_11_gram123_run8 : Option (Grid 12) := box5674_11_gram123_run8Rows.map Grid.ofRows
private theorem box5674_11_gram123_run8_eq : (box5674_11_gram123_run0.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a297)) = box5674_11_gram123_run8 := by decide +kernel

private def box5674_11_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram123_run8.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7))).map Grid.toRows)
private def box5674_11_gram123_run16 : Option (Grid 12) := box5674_11_gram123_run16Rows.map Grid.ofRows
private theorem box5674_11_gram123_run16_eq : (box5674_11_gram123_run8.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7)) = box5674_11_gram123_run16 := by decide +kernel

private def box5674_11_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram123_run16.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297))).map Grid.toRows)
private def box5674_11_gram123_run24 : Option (Grid 12) := box5674_11_gram123_run24Rows.map Grid.ofRows
private theorem box5674_11_gram123_run24_eq : (box5674_11_gram123_run16.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297)) = box5674_11_gram123_run24 := by decide +kernel

private def box5674_11_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram123_run24.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a29732975097))).map Grid.toRows)
private def box5674_11_gram123_run32 : Option (Grid 12) := box5674_11_gram123_run32Rows.map Grid.ofRows
private theorem box5674_11_gram123_run32_eq : (box5674_11_gram123_run24.bind (run row5674Orientation.signs 8 0x92739372321072a5a29595b3b93275902130532053a7a29732975097)) = box5674_11_gram123_run32 := by decide +kernel

private def box5674_11_gram123_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram123_run32.bind (run row5674Orientation.signs 6 0x92739372321072a5a29595b3))).map Grid.toRows)
private def box5674_11_gram123_run40 : Option (Grid 12) := box5674_11_gram123_run40Rows.map Grid.ofRows
private theorem box5674_11_gram123_run40_eq : (box5674_11_gram123_run32.bind (run row5674Orientation.signs 6 0x92739372321072a5a29595b3)) = box5674_11_gram123_run40 := by decide +kernel

private theorem box5674_11_gram123_run : box5674_11_gram117_right.bind (run row5674Orientation.signs 46 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a29772a5a29772a5a2b3ba93a39772937590) = box5674_11_gram123_run40 :=
  run_from_eq row5674Orientation.signs 8 38 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a29772a5a29772a5a2b3ba93a39772937590 box5674_11_gram123_run0_eq (run_from_eq row5674Orientation.signs 8 30 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a297 box5674_11_gram123_run8_eq (run_from_eq row5674Orientation.signs 8 22 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7 box5674_11_gram123_run16_eq (run_from_eq row5674Orientation.signs 8 14 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297 box5674_11_gram123_run24_eq (run_from_eq row5674Orientation.signs 8 6 0x92739372321072a5a29595b3b93275902130532053a7a29732975097 box5674_11_gram123_run32_eq (box5674_11_gram123_run40_eq)))))

def box5674_11_gram123 : Tree 12 := .close 46 0x92739372321072a5a29595b3b93275902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a59072759072a59072a29772a5a29772a5a2b3ba93a39772937590
private theorem box5674_11_gram123_checked : box5674_11_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram123_run (by decide +kernel)

def box5674_11_gram117 : Tree 12 := .split 12 0xa2954290b43095b6b396b162b062b9324091b29390634391 7 9 (-94017899261327) box5674_11_gram118 box5674_11_gram123
private theorem box5674_11_gram117_checked : box5674_11_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram117_run box5674_11_gram117_left_eq box5674_11_gram117_right_eq box5674_11_gram118_checked box5674_11_gram123_checked

private def box5674_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram116_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b2939263b932))).map Grid.toRows)
private def box5674_11_gram124_run0 : Option (Grid 12) := box5674_11_gram124_run0Rows.map Grid.ofRows
private theorem box5674_11_gram124_run0_eq : (box5674_11_gram116_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b2939263b932)) = box5674_11_gram124_run0 := by decide +kernel

private def box5674_11_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram124_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b293212130))).map Grid.toRows)
private def box5674_11_gram124_run8 : Option (Grid 12) := box5674_11_gram124_run8Rows.map Grid.ofRows
private theorem box5674_11_gram124_run8_eq : (box5674_11_gram124_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b293212130)) = box5674_11_gram124_run8 := by decide +kernel

private def box5674_11_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram124_run8.bind (run row5674Orientation.signs 3 0x72a5a29595b3))).map Grid.toRows)
private def box5674_11_gram124_run16 : Option (Grid 12) := box5674_11_gram124_run16Rows.map Grid.ofRows
private theorem box5674_11_gram124_run16_eq : (box5674_11_gram124_run8.bind (run row5674Orientation.signs 3 0x72a5a29595b3)) = box5674_11_gram124_run16 := by decide +kernel

private theorem box5674_11_gram124_run : box5674_11_gram116_right.bind (run row5674Orientation.signs 19 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b2939263b932) = box5674_11_gram124_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b2939263b932 box5674_11_gram124_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a29595b3a2b37593b2937293926353b293212130 box5674_11_gram124_run8_eq (box5674_11_gram124_run16_eq))

def box5674_11_gram124 : Tree 12 := .close 19 0x72a5a29595b3a2b37593b2937293926353b29321213095baa39753963296ba93b2939263b932
private theorem box5674_11_gram124_checked : box5674_11_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram124_run (by decide +kernel)

def box5674_11_gram116 : Tree 12 := .split 1 0xa194 3 9 (-97287158589098) box5674_11_gram117 box5674_11_gram124
private theorem box5674_11_gram116_checked : box5674_11_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram110_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram116_run box5674_11_gram116_left_eq box5674_11_gram116_right_eq box5674_11_gram117_checked box5674_11_gram124_checked

def box5674_11_gram110 : Tree 12 := .split 0 0x0 1 9 (70696465386395) box5674_11_gram111 box5674_11_gram116
private theorem box5674_11_gram110_checked : box5674_11_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram109_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram110_run box5674_11_gram110_left_eq box5674_11_gram110_right_eq box5674_11_gram111_checked box5674_11_gram116_checked

private theorem box5674_11_gram125_run : box5674_11_gram109_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram109_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram109_right

private def box5674_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram109_right 0 0 1 9 (70696465386395) false).map Grid.toRows)
private def box5674_11_gram125_left : Option (Grid 12) := box5674_11_gram125_leftRows.map Grid.ofRows
private theorem box5674_11_gram125_left_eq : splitChild? row5674Orientation.signs box5674_11_gram109_right 0 0 1 9 (70696465386395) false = box5674_11_gram125_left := by decide +kernel

private def box5674_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram109_right 0 0 1 9 (70696465386395) true).map Grid.toRows)
private def box5674_11_gram125_right : Option (Grid 12) := box5674_11_gram125_rightRows.map Grid.ofRows
private theorem box5674_11_gram125_right_eq : splitChild? row5674Orientation.signs box5674_11_gram109_right 0 0 1 9 (70696465386395) true = box5674_11_gram125_right := by decide +kernel

private def box5674_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram125_left.bind (run row5674Orientation.signs 8 0x9063b06295b672a5a2957693b293b9329321b293))).map Grid.toRows)
private def box5674_11_gram126_run0 : Option (Grid 12) := box5674_11_gram126_run0Rows.map Grid.ofRows
private theorem box5674_11_gram126_run0_eq : (box5674_11_gram125_left.bind (run row5674Orientation.signs 8 0x9063b06295b672a5a2957693b293b9329321b293)) = box5674_11_gram126_run0 := by decide +kernel

private def box5674_11_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram126_run0.bind (run row5674Orientation.signs 2 0x9063b062))).map Grid.toRows)
private def box5674_11_gram126_run8 : Option (Grid 12) := box5674_11_gram126_run8Rows.map Grid.ofRows
private theorem box5674_11_gram126_run8_eq : (box5674_11_gram126_run0.bind (run row5674Orientation.signs 2 0x9063b062)) = box5674_11_gram126_run8 := by decide +kernel

private theorem box5674_11_gram126_run : box5674_11_gram125_left.bind (run row5674Orientation.signs 10 0x9063b06295b672a5a2957693b293b9329321b293) = box5674_11_gram126_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x9063b06295b672a5a2957693b293b9329321b293 box5674_11_gram126_run0_eq (box5674_11_gram126_run8_eq)

private def box5674_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram126_run8 0 0 7 9 (-48336613357175) false).map Grid.toRows)
private def box5674_11_gram126_left : Option (Grid 12) := box5674_11_gram126_leftRows.map Grid.ofRows
private theorem box5674_11_gram126_left_eq : splitChild? row5674Orientation.signs box5674_11_gram126_run8 0 0 7 9 (-48336613357175) false = box5674_11_gram126_left := by decide +kernel

private def box5674_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram126_run8 0 0 7 9 (-48336613357175) true).map Grid.toRows)
private def box5674_11_gram126_right : Option (Grid 12) := box5674_11_gram126_rightRows.map Grid.ofRows
private theorem box5674_11_gram126_right_eq : splitChild? row5674Orientation.signs box5674_11_gram126_run8 0 0 7 9 (-48336613357175) true = box5674_11_gram126_right := by decide +kernel

private def box5674_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram126_left.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a17391735062b93265a7a697a397719676937590))).map Grid.toRows)
private def box5674_11_gram127_run0 : Option (Grid 12) := box5674_11_gram127_run0Rows.map Grid.ofRows
private theorem box5674_11_gram127_run0_eq : (box5674_11_gram126_left.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a17391735062b93265a7a697a397719676937590)) = box5674_11_gram127_run0 := by decide +kernel

private def box5674_11_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run0.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a1739173))).map Grid.toRows)
private def box5674_11_gram127_run8 : Option (Grid 12) := box5674_11_gram127_run8Rows.map Grid.ofRows
private theorem box5674_11_gram127_run8_eq : (box5674_11_gram127_run0.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a1739173)) = box5674_11_gram127_run8 := by decide +kernel

private def box5674_11_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run8.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b396))).map Grid.toRows)
private def box5674_11_gram127_run16 : Option (Grid 12) := box5674_11_gram127_run16Rows.map Grid.ofRows
private theorem box5674_11_gram127_run16_eq : (box5674_11_gram127_run8.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b396)) = box5674_11_gram127_run16 := by decide +kernel

private def box5674_11_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run16.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b293917390637192))).map Grid.toRows)
private def box5674_11_gram127_run24 : Option (Grid 12) := box5674_11_gram127_run24Rows.map Grid.ofRows
private theorem box5674_11_gram127_run24_eq : (box5674_11_gram127_run16.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b293917390637192)) = box5674_11_gram127_run24 := by decide +kernel

private def box5674_11_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run24.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7))).map Grid.toRows)
private def box5674_11_gram127_run32 : Option (Grid 12) := box5674_11_gram127_run32Rows.map Grid.ofRows
private theorem box5674_11_gram127_run32_eq : (box5674_11_gram127_run24.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7)) = box5674_11_gram127_run32 := by decide +kernel

private def box5674_11_gram127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run32.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693))).map Grid.toRows)
private def box5674_11_gram127_run40 : Option (Grid 12) := box5674_11_gram127_run40Rows.map Grid.ofRows
private theorem box5674_11_gram127_run40_eq : (box5674_11_gram127_run32.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693)) = box5674_11_gram127_run40 := by decide +kernel

private def box5674_11_gram127_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run40.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a7))).map Grid.toRows)
private def box5674_11_gram127_run48 : Option (Grid 12) := box5674_11_gram127_run48Rows.map Grid.ofRows
private theorem box5674_11_gram127_run48_eq : (box5674_11_gram127_run40.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a7)) = box5674_11_gram127_run48 := by decide +kernel

private def box5674_11_gram127_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run48.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173))).map Grid.toRows)
private def box5674_11_gram127_run56 : Option (Grid 12) := box5674_11_gram127_run56Rows.map Grid.ofRows
private theorem box5674_11_gram127_run56_eq : (box5674_11_gram127_run48.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173)) = box5674_11_gram127_run56 := by decide +kernel

private def box5674_11_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run56.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a7))).map Grid.toRows)
private def box5674_11_gram127_run64 : Option (Grid 12) := box5674_11_gram127_run64Rows.map Grid.ofRows
private theorem box5674_11_gram127_run64_eq : (box5674_11_gram127_run56.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a7)) = box5674_11_gram127_run64 := by decide +kernel

private def box5674_11_gram127_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run64.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a7))).map Grid.toRows)
private def box5674_11_gram127_run72 : Option (Grid 12) := box5674_11_gram127_run72Rows.map Grid.ofRows
private theorem box5674_11_gram127_run72_eq : (box5674_11_gram127_run64.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a7)) = box5674_11_gram127_run72 := by decide +kernel

private def box5674_11_gram127_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run72.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5))).map Grid.toRows)
private def box5674_11_gram127_run80 : Option (Grid 12) := box5674_11_gram127_run80Rows.map Grid.ofRows
private theorem box5674_11_gram127_run80_eq : (box5674_11_gram127_run72.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5)) = box5674_11_gram127_run80 := by decide +kernel

private def box5674_11_gram127_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run80.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a1739173906371929072))).map Grid.toRows)
private def box5674_11_gram127_run88 : Option (Grid 12) := box5674_11_gram127_run88Rows.map Grid.ofRows
private theorem box5674_11_gram127_run88_eq : (box5674_11_gram127_run80.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a1739173906371929072)) = box5674_11_gram127_run88 := by decide +kernel

private def box5674_11_gram127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run88.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b396))).map Grid.toRows)
private def box5674_11_gram127_run96 : Option (Grid 12) := box5674_11_gram127_run96Rows.map Grid.ofRows
private theorem box5674_11_gram127_run96_eq : (box5674_11_gram127_run88.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b396)) = box5674_11_gram127_run96 := by decide +kernel

private def box5674_11_gram127_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run96.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b390725062))).map Grid.toRows)
private def box5674_11_gram127_run104 : Option (Grid 12) := box5674_11_gram127_run104Rows.map Grid.ofRows
private theorem box5674_11_gram127_run104_eq : (box5674_11_gram127_run96.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b390725062)) = box5674_11_gram127_run104 := by decide +kernel

private def box5674_11_gram127_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run104.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b06250624091932175905320))).map Grid.toRows)
private def box5674_11_gram127_run112 : Option (Grid 12) := box5674_11_gram127_run112Rows.map Grid.ofRows
private theorem box5674_11_gram127_run112_eq : (box5674_11_gram127_run104.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b376939072b06250624091932175905320)) = box5674_11_gram127_run112 := by decide +kernel

private def box5674_11_gram127_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run112.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b3))).map Grid.toRows)
private def box5674_11_gram127_run120 : Option (Grid 12) := box5674_11_gram127_run120Rows.map Grid.ofRows
private theorem box5674_11_gram127_run120_eq : (box5674_11_gram127_run112.bind (run row5674Orientation.signs 8 0x65a753a7a697a3975097b39672a5a29595b3)) = box5674_11_gram127_run120 := by decide +kernel

private def box5674_11_gram127_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_run120.bind (run row5674Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box5674_11_gram127_run128 : Option (Grid 12) := box5674_11_gram127_run128Rows.map Grid.ofRows
private theorem box5674_11_gram127_run128_eq : (box5674_11_gram127_run120.bind (run row5674Orientation.signs 1 0x65a7)) = box5674_11_gram127_run128 := by decide +kernel

private theorem box5674_11_gram127_run : box5674_11_gram126_left.bind (run row5674Orientation.signs 129 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a17391735062b93265a7a697a397719676937590) = box5674_11_gram127_run128 :=
  run_from_eq row5674Orientation.signs 8 121 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a17391735062b93265a7a697a397719676937590 box5674_11_gram127_run0_eq (run_from_eq row5674Orientation.signs 8 113 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a1739173 box5674_11_gram127_run8_eq (run_from_eq row5674Orientation.signs 8 105 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b396 box5674_11_gram127_run16_eq (run_from_eq row5674Orientation.signs 8 97 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b293917390637192 box5674_11_gram127_run24_eq (run_from_eq row5674Orientation.signs 8 89 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7 box5674_11_gram127_run32_eq (run_from_eq row5674Orientation.signs 8 81 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693 box5674_11_gram127_run40_eq (run_from_eq row5674Orientation.signs 8 73 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a7 box5674_11_gram127_run48_eq (run_from_eq row5674Orientation.signs 8 65 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173 box5674_11_gram127_run56_eq (run_from_eq row5674Orientation.signs 8 57 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a7 box5674_11_gram127_run64_eq (run_from_eq row5674Orientation.signs 8 49 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a7 box5674_11_gram127_run72_eq (run_from_eq row5674Orientation.signs 8 41 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5 box5674_11_gram127_run80_eq (run_from_eq row5674Orientation.signs 8 33 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a1739173906371929072 box5674_11_gram127_run88_eq (run_from_eq row5674Orientation.signs 8 25 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b396 box5674_11_gram127_run96_eq (run_from_eq row5674Orientation.signs 8 17 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b390725062 box5674_11_gram127_run104_eq (run_from_eq row5674Orientation.signs 8 9 0x65a753a7a697a3975097b39672a5a29595b376939072b06250624091932175905320 box5674_11_gram127_run112_eq (run_from_eq row5674Orientation.signs 8 1 0x65a753a7a697a3975097b39672a5a29595b3 box5674_11_gram127_run120_eq (box5674_11_gram127_run128_eq))))))))))))))))

private def box5674_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram127_run128 0 0 3 9 (-114521366681254) false).map Grid.toRows)
private def box5674_11_gram127_left : Option (Grid 12) := box5674_11_gram127_leftRows.map Grid.ofRows
private theorem box5674_11_gram127_left_eq : splitChild? row5674Orientation.signs box5674_11_gram127_run128 0 0 3 9 (-114521366681254) false = box5674_11_gram127_left := by decide +kernel

private def box5674_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram127_run128 0 0 3 9 (-114521366681254) true).map Grid.toRows)
private def box5674_11_gram127_right : Option (Grid 12) := box5674_11_gram127_rightRows.map Grid.ofRows
private theorem box5674_11_gram127_right_eq : splitChild? row5674Orientation.signs box5674_11_gram127_run128 0 0 3 9 (-114521366681254) true = box5674_11_gram127_right := by decide +kernel

private def box5674_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_left.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b293729370939173907390637192b1625062b93243917590b4305320))).map Grid.toRows)
private def box5674_11_gram128_run0 : Option (Grid 12) := box5674_11_gram128_run0Rows.map Grid.ofRows
private theorem box5674_11_gram128_run0_eq : (box5674_11_gram127_left.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b293729370939173907390637192b1625062b93243917590b4305320)) = box5674_11_gram128_run0 := by decide +kernel

private def box5674_11_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run0.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b29372937093917390739063))).map Grid.toRows)
private def box5674_11_gram128_run8 : Option (Grid 12) := box5674_11_gram128_run8Rows.map Grid.ofRows
private theorem box5674_11_gram128_run8_eq : (box5674_11_gram128_run0.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b29372937093917390739063)) = box5674_11_gram128_run8 := by decide +kernel

private def box5674_11_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run8.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b194))).map Grid.toRows)
private def box5674_11_gram128_run16 : Option (Grid 12) := box5674_11_gram128_run16Rows.map Grid.ofRows
private theorem box5674_11_gram128_run16_eq : (box5674_11_gram128_run8.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b194)) = box5674_11_gram128_run16 := by decide +kernel

private def box5674_11_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run16.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7))).map Grid.toRows)
private def box5674_11_gram128_run24 : Option (Grid 12) := box5674_11_gram128_run24Rows.map Grid.ofRows
private theorem box5674_11_gram128_run24_eq : (box5674_11_gram128_run16.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7)) = box5674_11_gram128_run24 := by decide +kernel

private def box5674_11_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run24.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b932))).map Grid.toRows)
private def box5674_11_gram128_run32 : Option (Grid 12) := box5674_11_gram128_run32Rows.map Grid.ofRows
private theorem box5674_11_gram128_run32_eq : (box5674_11_gram128_run24.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b932)) = box5674_11_gram128_run32 := by decide +kernel

private def box5674_11_gram128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run32.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796))).map Grid.toRows)
private def box5674_11_gram128_run40 : Option (Grid 12) := box5674_11_gram128_run40Rows.map Grid.ofRows
private theorem box5674_11_gram128_run40_eq : (box5674_11_gram128_run32.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796)) = box5674_11_gram128_run40 := by decide +kernel

private def box5674_11_gram128_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run40.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b430))).map Grid.toRows)
private def box5674_11_gram128_run48 : Option (Grid 12) := box5674_11_gram128_run48Rows.map Grid.ofRows
private theorem box5674_11_gram128_run48_eq : (box5674_11_gram128_run40.bind (run row5674Orientation.signs 8 0x321021b632b5b275b265b18481747293652175907490b430)) = box5674_11_gram128_run48 := by decide +kernel

private def box5674_11_gram128_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram128_run48.bind (run row5674Orientation.signs 4 0x321021b632b5b275))).map Grid.toRows)
private def box5674_11_gram128_run56 : Option (Grid 12) := box5674_11_gram128_run56Rows.map Grid.ofRows
private theorem box5674_11_gram128_run56_eq : (box5674_11_gram128_run48.bind (run row5674Orientation.signs 4 0x321021b632b5b275)) = box5674_11_gram128_run56 := by decide +kernel

private theorem box5674_11_gram128_run : box5674_11_gram127_left.bind (run row5674Orientation.signs 60 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b293729370939173907390637192b1625062b93243917590b4305320) = box5674_11_gram128_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b293729370939173907390637192b1625062b93243917590b4305320 box5674_11_gram128_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b29372937093917390739063 box5674_11_gram128_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b194 box5674_11_gram128_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7 box5674_11_gram128_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b932 box5674_11_gram128_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796 box5674_11_gram128_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b632b5b275b265b18481747293652175907490b430 box5674_11_gram128_run48_eq (box5674_11_gram128_run56_eq)))))))

def box5674_11_gram128 : Tree 12 := .close 60 0x321021b632b5b275b265b18481747293652175907490b43021305320512074b853a732975097b796b39672a5a29595b351b35062b052b9324391b09140917590b430532065a753a7a697a397a2975097b39672a5a295b19495b37693b293729370939173907390637192b1625062b93243917590b4305320
private theorem box5674_11_gram128_checked : box5674_11_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram127_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram128_run (by decide +kernel)

private def box5674_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram127_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_11_gram129_run0 : Option (Grid 12) := box5674_11_gram129_run0Rows.map Grid.ofRows
private theorem box5674_11_gram129_run0_eq : (box5674_11_gram127_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_11_gram129_run0 := by decide +kernel

private theorem box5674_11_gram129_run : box5674_11_gram127_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_11_gram129_run0 :=
  box5674_11_gram129_run0_eq

def box5674_11_gram129 : Tree 12 := .close 1 0x9231
private theorem box5674_11_gram129_checked : box5674_11_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram129_run (by decide +kernel)

def box5674_11_gram127 : Tree 12 := .split 129 0x65a753a7a697a3975097b39672a5a29595b376939072b0625062409193217590532065a753a7509772a5a29595b3907250624391a2917590532065a753a75097b39672a5a29595b3a173917390637192907250627590532065a753a7a397509772a5a29595b35062a29193217590532065a753a75097b39695b350627590532065a753a7509795b3759053a795b37293a173917353b271925062b9327590532065a753a7a697a3975097b39672a595b37693b29390635062b93293217590532065a7a697509795b37693b2939173906371925062b932532065a753a7a3975097b39672a5a295a2919321759095b6a17391735062b93265a7a697a397719676937590 3 9 (-114521366681254) box5674_11_gram128 box5674_11_gram129
private theorem box5674_11_gram127_checked : box5674_11_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram126_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram127_run box5674_11_gram127_left_eq box5674_11_gram127_right_eq box5674_11_gram128_checked box5674_11_gram129_checked

private def box5674_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram126_right.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a6976197b796719691769076907371927691))).map Grid.toRows)
private def box5674_11_gram130_run0 : Option (Grid 12) := box5674_11_gram130_run0Rows.map Grid.ofRows
private theorem box5674_11_gram130_run0_eq : (box5674_11_gram126_right.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a6976197b796719691769076907371927691)) = box5674_11_gram130_run0 := by decide +kernel

private def box5674_11_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram130_run0.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a697))).map Grid.toRows)
private def box5674_11_gram130_run8 : Option (Grid 12) := box5674_11_gram130_run8Rows.map Grid.ofRows
private theorem box5674_11_gram130_run8_eq : (box5674_11_gram130_run0.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a697)) = box5674_11_gram130_run8 := by decide +kernel

private def box5674_11_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram130_run8.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173))).map Grid.toRows)
private def box5674_11_gram130_run16 : Option (Grid 12) := box5674_11_gram130_run16Rows.map Grid.ofRows
private theorem box5674_11_gram130_run16_eq : (box5674_11_gram130_run8.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173)) = box5674_11_gram130_run16 := by decide +kernel

private def box5674_11_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram130_run16.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a397))).map Grid.toRows)
private def box5674_11_gram130_run24 : Option (Grid 12) := box5674_11_gram130_run24Rows.map Grid.ofRows
private theorem box5674_11_gram130_run24_eq : (box5674_11_gram130_run16.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a397)) = box5674_11_gram130_run24 := by decide +kernel

private def box5674_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram130_run24.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174))).map Grid.toRows)
private def box5674_11_gram130_run32 : Option (Grid 12) := box5674_11_gram130_run32Rows.map Grid.ofRows
private theorem box5674_11_gram130_run32_eq : (box5674_11_gram130_run24.bind (run row5674Orientation.signs 8 0x21b6b184b430431081baa8b74097b487b1878174)) = box5674_11_gram130_run32 := by decide +kernel

private def box5674_11_gram130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram130_run32.bind (run row5674Orientation.signs 2 0x21b6b184))).map Grid.toRows)
private def box5674_11_gram130_run40 : Option (Grid 12) := box5674_11_gram130_run40Rows.map Grid.ofRows
private theorem box5674_11_gram130_run40_eq : (box5674_11_gram130_run32.bind (run row5674Orientation.signs 2 0x21b6b184)) = box5674_11_gram130_run40 := by decide +kernel

private theorem box5674_11_gram130_run : box5674_11_gram126_right.bind (run row5674Orientation.signs 42 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a6976197b796719691769076907371927691) = box5674_11_gram130_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a6976197b796719691769076907371927691 box5674_11_gram130_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a697 box5674_11_gram130_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173 box5674_11_gram130_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a397 box5674_11_gram130_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b184b430431081baa8b74097b487b1878174 box5674_11_gram130_run32_eq (box5674_11_gram130_run40_eq)))))

def box5674_11_gram130 : Tree 12 := .close 42 0x21b6b184b430431081baa8b74097b487b1878174a173b162b05240917431703174b8a3975097b43095ba75baba96b39671969173b0735062b93243914091932165a7a6976197b796719691769076907371927691
private theorem box5674_11_gram130_checked : box5674_11_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram126_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram130_run (by decide +kernel)

def box5674_11_gram126 : Tree 12 := .split 10 0x9063b06295b672a5a2957693b293b9329321b293 7 9 (-48336613357175) box5674_11_gram127 box5674_11_gram130
private theorem box5674_11_gram126_checked : box5674_11_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram125_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram126_run box5674_11_gram126_left_eq box5674_11_gram126_right_eq box5674_11_gram127_checked box5674_11_gram130_checked

private theorem box5674_11_gram131_run : box5674_11_gram125_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram125_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram125_right

private def box5674_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram125_right 0 0 3 9 (-97287158589098) false).map Grid.toRows)
private def box5674_11_gram131_left : Option (Grid 12) := box5674_11_gram131_leftRows.map Grid.ofRows
private theorem box5674_11_gram131_left_eq : splitChild? row5674Orientation.signs box5674_11_gram125_right 0 0 3 9 (-97287158589098) false = box5674_11_gram131_left := by decide +kernel

private def box5674_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram125_right 0 0 3 9 (-97287158589098) true).map Grid.toRows)
private def box5674_11_gram131_right : Option (Grid 12) := box5674_11_gram131_rightRows.map Grid.ofRows
private theorem box5674_11_gram131_right_eq : splitChild? row5674Orientation.signs box5674_11_gram125_right 0 0 3 9 (-97287158589098) true = box5674_11_gram131_right := by decide +kernel

private def box5674_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram131_left.bind (run row5674Orientation.signs 8 0x42904210b162b062b9324091b29390634391))).map Grid.toRows)
private def box5674_11_gram132_run0 : Option (Grid 12) := box5674_11_gram132_run0Rows.map Grid.ofRows
private theorem box5674_11_gram132_run0_eq : (box5674_11_gram131_left.bind (run row5674Orientation.signs 8 0x42904210b162b062b9324091b29390634391)) = box5674_11_gram132_run0 := by decide +kernel

private def box5674_11_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram132_run0.bind (run row5674Orientation.signs 1 0x4290))).map Grid.toRows)
private def box5674_11_gram132_run8 : Option (Grid 12) := box5674_11_gram132_run8Rows.map Grid.ofRows
private theorem box5674_11_gram132_run8_eq : (box5674_11_gram132_run0.bind (run row5674Orientation.signs 1 0x4290)) = box5674_11_gram132_run8 := by decide +kernel

private theorem box5674_11_gram132_run : box5674_11_gram131_left.bind (run row5674Orientation.signs 9 0x42904210b162b062b9324091b29390634391) = box5674_11_gram132_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x42904210b162b062b9324091b29390634391 box5674_11_gram132_run0_eq (box5674_11_gram132_run8_eq)

private def box5674_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram132_run8 0 0 7 9 (-48336613357175) false).map Grid.toRows)
private def box5674_11_gram132_left : Option (Grid 12) := box5674_11_gram132_leftRows.map Grid.ofRows
private theorem box5674_11_gram132_left_eq : splitChild? row5674Orientation.signs box5674_11_gram132_run8 0 0 7 9 (-48336613357175) false = box5674_11_gram132_left := by decide +kernel

private def box5674_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram132_run8 0 0 7 9 (-48336613357175) true).map Grid.toRows)
private def box5674_11_gram132_right : Option (Grid 12) := box5674_11_gram132_rightRows.map Grid.ofRows
private theorem box5674_11_gram132_right_eq : splitChild? row5674Orientation.signs box5674_11_gram132_run8 0 0 7 9 (-48336613357175) true = box5674_11_gram132_right := by decide +kernel

private def box5674_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram132_left.bind (run row5674Orientation.signs 2 0xb7967693))).map Grid.toRows)
private def box5674_11_gram133_run0 : Option (Grid 12) := box5674_11_gram133_run0Rows.map Grid.ofRows
private theorem box5674_11_gram133_run0_eq : (box5674_11_gram132_left.bind (run row5674Orientation.signs 2 0xb7967693)) = box5674_11_gram133_run0 := by decide +kernel

private theorem box5674_11_gram133_run : box5674_11_gram132_left.bind (run row5674Orientation.signs 2 0xb7967693) = box5674_11_gram133_run0 :=
  box5674_11_gram133_run0_eq

private def box5674_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram133_run0 0 0 1 9 (89441111009930) false).map Grid.toRows)
private def box5674_11_gram133_left : Option (Grid 12) := box5674_11_gram133_leftRows.map Grid.ofRows
private theorem box5674_11_gram133_left_eq : splitChild? row5674Orientation.signs box5674_11_gram133_run0 0 0 1 9 (89441111009930) false = box5674_11_gram133_left := by decide +kernel

private def box5674_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram133_run0 0 0 1 9 (89441111009930) true).map Grid.toRows)
private def box5674_11_gram133_right : Option (Grid 12) := box5674_11_gram133_rightRows.map Grid.ofRows
private theorem box5674_11_gram133_right_eq : splitChild? row5674Orientation.signs box5674_11_gram133_run0 0 0 1 9 (89441111009930) true = box5674_11_gram133_right := by decide +kernel

private def box5674_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram133_left.bind (run row5674Orientation.signs 8 0x749074b8409790749041b43043104097b396b091402174b8b496b19464924291b4304230421043914091))).map Grid.toRows)
private def box5674_11_gram134_run0 : Option (Grid 12) := box5674_11_gram134_run0Rows.map Grid.ofRows
private theorem box5674_11_gram134_run0_eq : (box5674_11_gram133_left.bind (run row5674Orientation.signs 8 0x749074b8409790749041b43043104097b396b091402174b8b496b19464924291b4304230421043914091)) = box5674_11_gram134_run0 := by decide +kernel

private def box5674_11_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram134_run0.bind (run row5674Orientation.signs 8 0x749074b8409790749041b43043104097b396b091402174b8b496))).map Grid.toRows)
private def box5674_11_gram134_run8 : Option (Grid 12) := box5674_11_gram134_run8Rows.map Grid.ofRows
private theorem box5674_11_gram134_run8_eq : (box5674_11_gram134_run0.bind (run row5674Orientation.signs 8 0x749074b8409790749041b43043104097b396b091402174b8b496)) = box5674_11_gram134_run8 := by decide +kernel

private def box5674_11_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram134_run8.bind (run row5674Orientation.signs 5 0x749074b8409790749041))).map Grid.toRows)
private def box5674_11_gram134_run16 : Option (Grid 12) := box5674_11_gram134_run16Rows.map Grid.ofRows
private theorem box5674_11_gram134_run16_eq : (box5674_11_gram134_run8.bind (run row5674Orientation.signs 5 0x749074b8409790749041)) = box5674_11_gram134_run16 := by decide +kernel

private theorem box5674_11_gram134_run : box5674_11_gram133_left.bind (run row5674Orientation.signs 21 0x749074b8409790749041b43043104097b396b091402174b8b496b19464924291b4304230421043914091) = box5674_11_gram134_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x749074b8409790749041b43043104097b396b091402174b8b496b19464924291b4304230421043914091 box5674_11_gram134_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x749074b8409790749041b43043104097b396b091402174b8b496 box5674_11_gram134_run8_eq (box5674_11_gram134_run16_eq))

def box5674_11_gram134 : Tree 12 := .close 21 0x749074b8409790749041b43043104097b396b091402174b8b496b19464924291b4304230421043914091
private theorem box5674_11_gram134_checked : box5674_11_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram134_run (by decide +kernel)

private def box5674_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram133_right.bind (run row5674Orientation.signs 8 0x42104297409772a5a295749074b8b49672936492b932429140919261))).map Grid.toRows)
private def box5674_11_gram135_run0 : Option (Grid 12) := box5674_11_gram135_run0Rows.map Grid.ofRows
private theorem box5674_11_gram135_run0_eq : (box5674_11_gram133_right.bind (run row5674Orientation.signs 8 0x42104297409772a5a295749074b8b49672936492b932429140919261)) = box5674_11_gram135_run0 := by decide +kernel

private def box5674_11_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram135_run0.bind (run row5674Orientation.signs 6 0x42104297409772a5a2957490))).map Grid.toRows)
private def box5674_11_gram135_run8 : Option (Grid 12) := box5674_11_gram135_run8Rows.map Grid.ofRows
private theorem box5674_11_gram135_run8_eq : (box5674_11_gram135_run0.bind (run row5674Orientation.signs 6 0x42104297409772a5a2957490)) = box5674_11_gram135_run8 := by decide +kernel

private theorem box5674_11_gram135_run : box5674_11_gram133_right.bind (run row5674Orientation.signs 14 0x42104297409772a5a295749074b8b49672936492b932429140919261) = box5674_11_gram135_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x42104297409772a5a295749074b8b49672936492b932429140919261 box5674_11_gram135_run0_eq (box5674_11_gram135_run8_eq)

def box5674_11_gram135 : Tree 12 := .close 14 0x42104297409772a5a295749074b8b49672936492b932429140919261
private theorem box5674_11_gram135_checked : box5674_11_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram133_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram135_run (by decide +kernel)

def box5674_11_gram133 : Tree 12 := .split 2 0xb7967693 1 9 (89441111009930) box5674_11_gram134 box5674_11_gram135
private theorem box5674_11_gram133_checked : box5674_11_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram132_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram133_run box5674_11_gram133_left_eq box5674_11_gram133_right_eq box5674_11_gram134_checked box5674_11_gram135_checked

private def box5674_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram132_right.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291423072a5a295429095baba9640917290a697b796907676939073))).map Grid.toRows)
private def box5674_11_gram136_run0 : Option (Grid 12) := box5674_11_gram136_run0Rows.map Grid.ofRows
private theorem box5674_11_gram136_run0_eq : (box5674_11_gram132_right.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291423072a5a295429095baba9640917290a697b796907676939073)) = box5674_11_gram136_run0 := by decide +kernel

private def box5674_11_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram136_run0.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291423072a5a295429095ba))).map Grid.toRows)
private def box5674_11_gram136_run8 : Option (Grid 12) := box5674_11_gram136_run8Rows.map Grid.ofRows
private theorem box5674_11_gram136_run8_eq : (box5674_11_gram136_run0.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291423072a5a295429095ba)) = box5674_11_gram136_run8 := by decide +kernel

private def box5674_11_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram136_run8.bind (run row5674Orientation.signs 4 0x42104297409774b8))).map Grid.toRows)
private def box5674_11_gram136_run16 : Option (Grid 12) := box5674_11_gram136_run16Rows.map Grid.ofRows
private theorem box5674_11_gram136_run16_eq : (box5674_11_gram136_run8.bind (run row5674Orientation.signs 4 0x42104297409774b8)) = box5674_11_gram136_run16 := by decide +kernel

private theorem box5674_11_gram136_run : box5674_11_gram132_right.bind (run row5674Orientation.signs 20 0x42104297409774b8b49664924291423072a5a295429095baba9640917290a697b796907676939073) = box5674_11_gram136_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x42104297409774b8b49664924291423072a5a295429095baba9640917290a697b796907676939073 box5674_11_gram136_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x42104297409774b8b49664924291423072a5a295429095ba box5674_11_gram136_run8_eq (box5674_11_gram136_run16_eq))

def box5674_11_gram136 : Tree 12 := .close 20 0x42104297409774b8b49664924291423072a5a295429095baba9640917290a697b796907676939073
private theorem box5674_11_gram136_checked : box5674_11_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram136_run (by decide +kernel)

def box5674_11_gram132 : Tree 12 := .split 9 0x42904210b162b062b9324091b29390634391 7 9 (-48336613357175) box5674_11_gram133 box5674_11_gram136
private theorem box5674_11_gram132_checked : box5674_11_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram131_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram132_run box5674_11_gram132_left_eq box5674_11_gram132_right_eq box5674_11_gram133_checked box5674_11_gram136_checked

private def box5674_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram131_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263))).map Grid.toRows)
private def box5674_11_gram137_run0 : Option (Grid 12) := box5674_11_gram137_run0Rows.map Grid.ofRows
private theorem box5674_11_gram137_run0_eq : (box5674_11_gram131_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263)) = box5674_11_gram137_run0 := by decide +kernel

private def box5674_11_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram137_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062))).map Grid.toRows)
private def box5674_11_gram137_run8 : Option (Grid 12) := box5674_11_gram137_run8Rows.map Grid.ofRows
private theorem box5674_11_gram137_run8_eq : (box5674_11_gram137_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3906353b2b0625062)) = box5674_11_gram137_run8 := by decide +kernel

private def box5674_11_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram137_run8.bind (run row5674Orientation.signs 2 0x60526032))).map Grid.toRows)
private def box5674_11_gram137_run16 : Option (Grid 12) := box5674_11_gram137_run16Rows.map Grid.ofRows
private theorem box5674_11_gram137_run16_eq : (box5674_11_gram137_run8.bind (run row5674Orientation.signs 2 0x60526032)) = box5674_11_gram137_run16 := by decide +kernel

private theorem box5674_11_gram137_run : box5674_11_gram131_right.bind (run row5674Orientation.signs 18 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263) = box5674_11_gram137_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263 box5674_11_gram137_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x6052603265b03210509795b3906353b2b0625062 box5674_11_gram137_run8_eq (box5674_11_gram137_run16_eq))

def box5674_11_gram137 : Tree 12 := .close 18 0x6052603265b03210509795b3906353b2b0625062b93260329321213053963296b2939263
private theorem box5674_11_gram137_checked : box5674_11_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram131_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram137_run (by decide +kernel)

def box5674_11_gram131 : Tree 12 := .split 0 0x0 3 9 (-97287158589098) box5674_11_gram132 box5674_11_gram137
private theorem box5674_11_gram131_checked : box5674_11_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram125_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram131_run box5674_11_gram131_left_eq box5674_11_gram131_right_eq box5674_11_gram132_checked box5674_11_gram137_checked

def box5674_11_gram125 : Tree 12 := .split 0 0x0 1 9 (70696465386395) box5674_11_gram126 box5674_11_gram131
private theorem box5674_11_gram125_checked : box5674_11_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram109_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram125_run box5674_11_gram125_left_eq box5674_11_gram125_right_eq box5674_11_gram126_checked box5674_11_gram131_checked

def box5674_11_gram109 : Tree 12 := .split 20 0x32106032213053203210213032102130321021303210213032105062603293212130321021303296 7 9 (-71177256309251) box5674_11_gram110 box5674_11_gram125
theorem box5674_11_gram109_checked : box5674_11_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram109_run box5674_11_gram109_left_eq box5674_11_gram109_right_eq box5674_11_gram110_checked box5674_11_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
