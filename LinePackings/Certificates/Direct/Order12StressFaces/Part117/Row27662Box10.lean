module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27662_10_start : Option (Grid 12) := box27662_10_startRows.map Grid.ofRows
private theorem box27662_10_start_eq : (some (angleStart row27662Pattern row27662Cuts (207482242207841, 207851678114774))) = box27662_10_start := by decide +kernel

private def box27662_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_start.bind (run row27662Orientation.signs 10 0xb576b27697b476b2b2767184a152a05243909240))).map Grid.toRows)
private def box27662_10_gram0_run0 : Option (Grid 12) := box27662_10_gram0_run0Rows.map Grid.ofRows
private theorem box27662_10_gram0_run0_eq : (box27662_10_start.bind (run row27662Orientation.signs 10 0xb576b27697b476b2b2767184a152a05243909240)) = box27662_10_gram0_run0 := by decide +kernel

private theorem box27662_10_gram0_run : box27662_10_start.bind (run row27662Orientation.signs 10 0xb576b27697b476b2b2767184a152a05243909240) = box27662_10_gram0_run0 :=
  box27662_10_gram0_run0_eq

private def box27662_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram0_run0 0 0 1 7 (-114965182942013) false).map Grid.toRows)
private def box27662_10_gram0_left : Option (Grid 12) := box27662_10_gram0_leftRows.map Grid.ofRows
private theorem box27662_10_gram0_left_eq : splitChild? row27662Orientation.signs box27662_10_gram0_run0 0 0 1 7 (-114965182942013) false = box27662_10_gram0_left := by decide +kernel

private def box27662_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram0_run0 0 0 1 7 (-114965182942013) true).map Grid.toRows)
private def box27662_10_gram0_right : Option (Grid 12) := box27662_10_gram0_rightRows.map Grid.ofRows
private theorem box27662_10_gram0_right_eq : splitChild? row27662Orientation.signs box27662_10_gram0_run0 0 0 1 7 (-114965182942013) true = box27662_10_gram0_right := by decide +kernel

private def box27662_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram0_left.bind (run row27662Orientation.signs 24 0xa1b8a1758175b193917385a2b3a2ba82b271a23173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271))).map Grid.toRows)
private def box27662_10_gram1_run0 : Option (Grid 12) := box27662_10_gram1_run0Rows.map Grid.ofRows
private theorem box27662_10_gram1_run0_eq : (box27662_10_gram0_left.bind (run row27662Orientation.signs 24 0xa1b8a1758175b193917385a2b3a2ba82b271a23173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271)) = box27662_10_gram1_run0 := by decide +kernel

private theorem box27662_10_gram1_run : box27662_10_gram0_left.bind (run row27662Orientation.signs 24 0xa1b8a1758175b193917385a2b3a2ba82b271a23173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271) = box27662_10_gram1_run0 :=
  box27662_10_gram1_run0_eq

def box27662_10_gram1 : Tree 12 := .close 24 0xa1b8a1758175b193917385a2b3a2ba82b271a23173212130321032a8b1a821b7a287b18771a5a1759174ba82a7818271
private theorem box27662_10_gram1_checked : box27662_10_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_10_gram1_run (by decide +kernel)

private def box27662_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_10_gram2_run0 : Option (Grid 12) := box27662_10_gram2_run0Rows.map Grid.ofRows
private theorem box27662_10_gram2_run0_eq : (box27662_10_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_10_gram2_run0 := by decide +kernel

private theorem box27662_10_gram2_run : box27662_10_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_10_gram2_run0 :=
  box27662_10_gram2_run0_eq

private def box27662_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram2_run0 0 0 3 7 (118224929257558) false).map Grid.toRows)
private def box27662_10_gram2_left : Option (Grid 12) := box27662_10_gram2_leftRows.map Grid.ofRows
private theorem box27662_10_gram2_left_eq : splitChild? row27662Orientation.signs box27662_10_gram2_run0 0 0 3 7 (118224929257558) false = box27662_10_gram2_left := by decide +kernel

private def box27662_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram2_run0 0 0 3 7 (118224929257558) true).map Grid.toRows)
private def box27662_10_gram2_right : Option (Grid 12) := box27662_10_gram2_rightRows.map Grid.ofRows
private theorem box27662_10_gram2_right_eq : splitChild? row27662Orientation.signs box27662_10_gram2_run0 0 0 3 7 (118224929257558) true = box27662_10_gram2_right := by decide +kernel

private def box27662_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram2_left.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_10_gram3_run0 : Option (Grid 12) := box27662_10_gram3_run0Rows.map Grid.ofRows
private theorem box27662_10_gram3_run0_eq : (box27662_10_gram2_left.bind (run row27662Orientation.signs 1 0xb387)) = box27662_10_gram3_run0 := by decide +kernel

private theorem box27662_10_gram3_run : box27662_10_gram2_left.bind (run row27662Orientation.signs 1 0xb387) = box27662_10_gram3_run0 :=
  box27662_10_gram3_run0_eq

private def box27662_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram3_run0 0 0 1 7 (-69685450903132) false).map Grid.toRows)
private def box27662_10_gram3_left : Option (Grid 12) := box27662_10_gram3_leftRows.map Grid.ofRows
private theorem box27662_10_gram3_left_eq : splitChild? row27662Orientation.signs box27662_10_gram3_run0 0 0 1 7 (-69685450903132) false = box27662_10_gram3_left := by decide +kernel

private def box27662_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram3_run0 0 0 1 7 (-69685450903132) true).map Grid.toRows)
private def box27662_10_gram3_right : Option (Grid 12) := box27662_10_gram3_rightRows.map Grid.ofRows
private theorem box27662_10_gram3_right_eq : splitChild? row27662Orientation.signs box27662_10_gram3_run0 0 0 1 7 (-69685450903132) true = box27662_10_gram3_right := by decide +kernel

private def box27662_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram3_left.bind (run row27662Orientation.signs 5 0xb187a475a78154718271))).map Grid.toRows)
private def box27662_10_gram4_run0 : Option (Grid 12) := box27662_10_gram4_run0Rows.map Grid.ofRows
private theorem box27662_10_gram4_run0_eq : (box27662_10_gram3_left.bind (run row27662Orientation.signs 5 0xb187a475a78154718271)) = box27662_10_gram4_run0 := by decide +kernel

private theorem box27662_10_gram4_run : box27662_10_gram3_left.bind (run row27662Orientation.signs 5 0xb187a475a78154718271) = box27662_10_gram4_run0 :=
  box27662_10_gram4_run0_eq

private def box27662_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram4_run0 0 0 3 7 (73411554828950) false).map Grid.toRows)
private def box27662_10_gram4_left : Option (Grid 12) := box27662_10_gram4_leftRows.map Grid.ofRows
private theorem box27662_10_gram4_left_eq : splitChild? row27662Orientation.signs box27662_10_gram4_run0 0 0 3 7 (73411554828950) false = box27662_10_gram4_left := by decide +kernel

private def box27662_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram4_run0 0 0 3 7 (73411554828950) true).map Grid.toRows)
private def box27662_10_gram4_right : Option (Grid 12) := box27662_10_gram4_rightRows.map Grid.ofRows
private theorem box27662_10_gram4_right_eq : splitChild? row27662Orientation.signs box27662_10_gram4_run0 0 0 3 7 (73411554828950) true = box27662_10_gram4_right := by decide +kernel

private def box27662_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram4_left.bind (run row27662Orientation.signs 31 0x704370a1a0314031435043b9a1b8b4a8b3a8a387a475a175b493b193a783ba7354739143502143b9b4a873a8b3a7b1a7a38721a5a475a175a783ba73a753))).map Grid.toRows)
private def box27662_10_gram5_run0 : Option (Grid 12) := box27662_10_gram5_run0Rows.map Grid.ofRows
private theorem box27662_10_gram5_run0_eq : (box27662_10_gram4_left.bind (run row27662Orientation.signs 31 0x704370a1a0314031435043b9a1b8b4a8b3a8a387a475a175b493b193a783ba7354739143502143b9b4a873a8b3a7b1a7a38721a5a475a175a783ba73a753)) = box27662_10_gram5_run0 := by decide +kernel

private theorem box27662_10_gram5_run : box27662_10_gram4_left.bind (run row27662Orientation.signs 31 0x704370a1a0314031435043b9a1b8b4a8b3a8a387a475a175b493b193a783ba7354739143502143b9b4a873a8b3a7b1a7a38721a5a475a175a783ba73a753) = box27662_10_gram5_run0 :=
  box27662_10_gram5_run0_eq

def box27662_10_gram5 : Tree 12 := .close 31 0x704370a1a0314031435043b9a1b8b4a8b3a8a387a475a175b493b193a783ba7354739143502143b9b4a873a8b3a7b1a7a38721a5a475a175a783ba73a753
private theorem box27662_10_gram5_checked : box27662_10_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_10_gram5_run (by decide +kernel)

private def box27662_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram4_right.bind (run row27662Orientation.signs 5 0x50212130321021303271))).map Grid.toRows)
private def box27662_10_gram6_run0 : Option (Grid 12) := box27662_10_gram6_run0Rows.map Grid.ofRows
private theorem box27662_10_gram6_run0_eq : (box27662_10_gram4_right.bind (run row27662Orientation.signs 5 0x50212130321021303271)) = box27662_10_gram6_run0 := by decide +kernel

private theorem box27662_10_gram6_run : box27662_10_gram4_right.bind (run row27662Orientation.signs 5 0x50212130321021303271) = box27662_10_gram6_run0 :=
  box27662_10_gram6_run0_eq

private def box27662_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram6_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27662_10_gram6_left : Option (Grid 12) := box27662_10_gram6_leftRows.map Grid.ofRows
private theorem box27662_10_gram6_left_eq : splitChild? row27662Orientation.signs box27662_10_gram6_run0 0 0 1 7 (-92325316922573) false = box27662_10_gram6_left := by decide +kernel

private def box27662_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram6_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27662_10_gram6_right : Option (Grid 12) := box27662_10_gram6_rightRows.map Grid.ofRows
private theorem box27662_10_gram6_right_eq : splitChild? row27662Orientation.signs box27662_10_gram6_run0 0 0 1 7 (-92325316922573) true = box27662_10_gram6_right := by decide +kernel

private def box27662_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram6_left.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a7539753527170317321532198409540a93021303210b0839173807380325271a0517031403173214350213032108273a031502121303210a175a0435043a7815471437182713271))).map Grid.toRows)
private def box27662_10_gram7_run0 : Option (Grid 12) := box27662_10_gram7_run0Rows.map Grid.ofRows
private theorem box27662_10_gram7_run0_eq : (box27662_10_gram6_left.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a7539753527170317321532198409540a93021303210b0839173807380325271a0517031403173214350213032108273a031502121303210a175a0435043a7815471437182713271)) = box27662_10_gram7_run0 := by decide +kernel

private def box27662_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram7_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a753975352717031))).map Grid.toRows)
private def box27662_10_gram7_run32 : Option (Grid 12) := box27662_10_gram7_run32Rows.map Grid.ofRows
private theorem box27662_10_gram7_run32_eq : (box27662_10_gram7_run0.bind (run row27662Orientation.signs 32 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a753975352717031)) = box27662_10_gram7_run32 := by decide +kernel

private def box27662_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram7_run32.bind (run row27662Orientation.signs 27 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a3))).map Grid.toRows)
private def box27662_10_gram7_run64 : Option (Grid 12) := box27662_10_gram7_run64Rows.map Grid.ofRows
private theorem box27662_10_gram7_run64_eq : (box27662_10_gram7_run32.bind (run row27662Orientation.signs 27 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a3)) = box27662_10_gram7_run64 := by decide +kernel

private theorem box27662_10_gram7_run : box27662_10_gram6_left.bind (run row27662Orientation.signs 91 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a7539753527170317321532198409540a93021303210b0839173807380325271a0517031403173214350213032108273a031502121303210a175a0435043a7815471437182713271) = box27662_10_gram7_run64 :=
  run_from_eq row27662Orientation.signs 32 59 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a7539753527170317321532198409540a93021303210b0839173807380325271a0517031403173214350213032108273a031502121303210a175a0435043a7815471437182713271 box27662_10_gram7_run0_eq (run_from_eq row27662Orientation.signs 32 27 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a753975352717031 box27662_10_gram7_run32_eq (box27662_10_gram7_run64_eq))

def box27662_10_gram7 : Tree 12 := .close 91 0xb0a4b094a094ba93a953a4534053b490a49095405340543043b9b4a8ba81b071a0314031b321a490435043a9a9b8b1a8a475a17598a395a3ba93b193a9537032a781b3a7b1a7b497b097a975ba7398739573a7535043a132a97173215321502121303210a9b8b3a7a283ba73b073a7539753527170317321532198409540a93021303210b0839173807380325271a0517031403173214350213032108273a031502121303210a175a0435043a7815471437182713271
private theorem box27662_10_gram7_checked : box27662_10_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27662_10_gram7_run (by decide +kernel)

private def box27662_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram6_right.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_10_gram8_run0 : Option (Grid 12) := box27662_10_gram8_run0Rows.map Grid.ofRows
private theorem box27662_10_gram8_run0_eq : (box27662_10_gram6_right.bind (run row27662Orientation.signs 1 0x5471)) = box27662_10_gram8_run0 := by decide +kernel

private theorem box27662_10_gram8_run : box27662_10_gram6_right.bind (run row27662Orientation.signs 1 0x5471) = box27662_10_gram8_run0 :=
  box27662_10_gram8_run0_eq

private def box27662_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram8_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27662_10_gram8_left : Option (Grid 12) := box27662_10_gram8_leftRows.map Grid.ofRows
private theorem box27662_10_gram8_left_eq : splitChild? row27662Orientation.signs box27662_10_gram8_run0 0 0 3 7 (95818242043254) false = box27662_10_gram8_left := by decide +kernel

private def box27662_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram8_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27662_10_gram8_right : Option (Grid 12) := box27662_10_gram8_rightRows.map Grid.ofRows
private theorem box27662_10_gram8_right_eq : splitChild? row27662Orientation.signs box27662_10_gram8_run0 0 0 3 7 (95818242043254) true = box27662_10_gram8_right := by decide +kernel

private def box27662_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram8_left.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8b1a791435043a481a9719741a93043b9a1b8b4a8a084b193ba739143a0438571854143b9b4a8b3a7b1a7a475a175a783b083ba73987381738073a75353717031))).map Grid.toRows)
private def box27662_10_gram9_run0 : Option (Grid 12) := box27662_10_gram9_run0Rows.map Grid.ofRows
private theorem box27662_10_gram9_run0_eq : (box27662_10_gram8_left.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8b1a791435043a481a9719741a93043b9a1b8b4a8a084b193ba739143a0438571854143b9b4a8b3a7b1a7a475a175a783b083ba73987381738073a75353717031)) = box27662_10_gram9_run0 := by decide +kernel

private def box27662_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram9_run0.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8))).map Grid.toRows)
private def box27662_10_gram9_run32 : Option (Grid 12) := box27662_10_gram9_run32Rows.map Grid.ofRows
private theorem box27662_10_gram9_run32_eq : (box27662_10_gram9_run0.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8)) = box27662_10_gram9_run32 := by decide +kernel

private def box27662_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram9_run32.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143))).map Grid.toRows)
private def box27662_10_gram9_run64 : Option (Grid 12) := box27662_10_gram9_run64Rows.map Grid.ofRows
private theorem box27662_10_gram9_run64_eq : (box27662_10_gram9_run32.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143)) = box27662_10_gram9_run64 := by decide +kernel

private def box27662_10_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram9_run64.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a490))).map Grid.toRows)
private def box27662_10_gram9_run96 : Option (Grid 12) := box27662_10_gram9_run96Rows.map Grid.ofRows
private theorem box27662_10_gram9_run96_eq : (box27662_10_gram9_run64.bind (run row27662Orientation.signs 32 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a490)) = box27662_10_gram9_run96 := by decide +kernel

private def box27662_10_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram9_run96.bind (run row27662Orientation.signs 31 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084))).map Grid.toRows)
private def box27662_10_gram9_run128 : Option (Grid 12) := box27662_10_gram9_run128Rows.map Grid.ofRows
private theorem box27662_10_gram9_run128_eq : (box27662_10_gram9_run96.bind (run row27662Orientation.signs 31 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084)) = box27662_10_gram9_run128 := by decide +kernel

private theorem box27662_10_gram9_run : box27662_10_gram8_left.bind (run row27662Orientation.signs 159 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8b1a791435043a481a9719741a93043b9a1b8b4a8a084b193ba739143a0438571854143b9b4a8b3a7b1a7a475a175a783b083ba73987381738073a75353717031) = box27662_10_gram9_run128 :=
  run_from_eq row27662Orientation.signs 32 127 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8b1a791435043a481a9719741a93043b9a1b8b4a8a084b193ba739143a0438571854143b9b4a8b3a7b1a7a475a175a783b083ba73987381738073a75353717031 box27662_10_gram9_run0_eq (run_from_eq row27662Orientation.signs 32 95 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8 box27662_10_gram9_run32_eq (run_from_eq row27662Orientation.signs 32 63 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143 box27662_10_gram9_run64_eq (run_from_eq row27662Orientation.signs 32 31 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a490 box27662_10_gram9_run96_eq (box27662_10_gram9_run128_eq))))

def box27662_10_gram9 : Tree 12 := .close 159 0xb3a9a9b7b3a7a387a97597a4b39495a3a783a473a953a781ba71a7519541b490a4904390531043b9a9b8a3b8a1b8b7a8b4a8b3a7a475b394b194b094a084ba939143a0435043b081a75140515021b490a49043902180a940984043b9a9b8a1b8b4a8b497b175b194b094a084b5938273a04380435043b08140519741a49043909840321043b9a9b8b7a8b4a8b497b175a08495a3b5939143a04380435043ba81405197419541a490984043b9a9b8b7a8b4a8b175b19498a3ba93b5939143a043804350439541a4904390a94043b9a9b8b5a8b4a8b497a08498a3ba9340519741a940a9b8a08498a3a9539143a0435043a48140519541a94043b9a1b8b4a8b1a791435043a481a9719741a93043b9a1b8b4a8a084b193ba739143a0438571854143b9b4a8b3a7b1a7a475a175a783b083ba73987381738073a75353717031
private theorem box27662_10_gram9_checked : box27662_10_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27662_10_gram9_run (by decide +kernel)

private def box27662_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram8_right.bind (run row27662Orientation.signs 28 0x703250213210ba738273a75395402130321085215321213032102130321021303210a175b083987395738273917321738073a75332717031))).map Grid.toRows)
private def box27662_10_gram10_run0 : Option (Grid 12) := box27662_10_gram10_run0Rows.map Grid.ofRows
private theorem box27662_10_gram10_run0_eq : (box27662_10_gram8_right.bind (run row27662Orientation.signs 28 0x703250213210ba738273a75395402130321085215321213032102130321021303210a175b083987395738273917321738073a75332717031)) = box27662_10_gram10_run0 := by decide +kernel

private theorem box27662_10_gram10_run : box27662_10_gram8_right.bind (run row27662Orientation.signs 28 0x703250213210ba738273a75395402130321085215321213032102130321021303210a175b083987395738273917321738073a75332717031) = box27662_10_gram10_run0 :=
  box27662_10_gram10_run0_eq

private def box27662_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram10_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27662_10_gram10_left : Option (Grid 12) := box27662_10_gram10_leftRows.map Grid.ofRows
private theorem box27662_10_gram10_left_eq : splitChild? row27662Orientation.signs box27662_10_gram10_run0 0 0 1 7 (-81005383912853) false = box27662_10_gram10_left := by decide +kernel

private def box27662_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram10_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27662_10_gram10_right : Option (Grid 12) := box27662_10_gram10_rightRows.map Grid.ofRows
private theorem box27662_10_gram10_right_eq : splitChild? row27662Orientation.signs box27662_10_gram10_run0 0 0 1 7 (-81005383912853) true = box27662_10_gram10_right := by decide +kernel

private def box27662_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram10_left.bind (run row27662Orientation.signs 18 0x52b9b5a8b2a6ba75b593a2539253b35285715271532195402130b5a88132857154713271))).map Grid.toRows)
private def box27662_10_gram11_run0 : Option (Grid 12) := box27662_10_gram11_run0Rows.map Grid.ofRows
private theorem box27662_10_gram11_run0_eq : (box27662_10_gram10_left.bind (run row27662Orientation.signs 18 0x52b9b5a8b2a6ba75b593a2539253b35285715271532195402130b5a88132857154713271)) = box27662_10_gram11_run0 := by decide +kernel

private theorem box27662_10_gram11_run : box27662_10_gram10_left.bind (run row27662Orientation.signs 18 0x52b9b5a8b2a6ba75b593a2539253b35285715271532195402130b5a88132857154713271) = box27662_10_gram11_run0 :=
  box27662_10_gram11_run0_eq

def box27662_10_gram11 : Tree 12 := .close 18 0x52b9b5a8b2a6ba75b593a2539253b35285715271532195402130b5a88132857154713271
private theorem box27662_10_gram11_checked : box27662_10_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_10_gram11_run (by decide +kernel)

private def box27662_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram10_right.bind (run row27662Orientation.signs 32 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175b593b193975376b2b352a971405198409540b5a8a475ba73b073a7535043a982b3524051532143509840b5a88073925350436152857154714371527197417031))).map Grid.toRows)
private def box27662_10_gram12_run0 : Option (Grid 12) := box27662_10_gram12_run0Rows.map Grid.ofRows
private theorem box27662_10_gram12_run0_eq : (box27662_10_gram10_right.bind (run row27662Orientation.signs 32 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175b593b193975376b2b352a971405198409540b5a8a475ba73b073a7535043a982b3524051532143509840b5a88073925350436152857154714371527197417031)) = box27662_10_gram12_run0 := by decide +kernel

private def box27662_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram12_run0.bind (run row27662Orientation.signs 32 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175))).map Grid.toRows)
private def box27662_10_gram12_run32 : Option (Grid 12) := box27662_10_gram12_run32Rows.map Grid.ofRows
private theorem box27662_10_gram12_run32_eq : (box27662_10_gram12_run0.bind (run row27662Orientation.signs 32 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175)) = box27662_10_gram12_run32 := by decide +kernel

private def box27662_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram12_run32.bind (run row27662Orientation.signs 32 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175))).map Grid.toRows)
private def box27662_10_gram12_run64 : Option (Grid 12) := box27662_10_gram12_run64Rows.map Grid.ofRows
private theorem box27662_10_gram12_run64_eq : (box27662_10_gram12_run32.bind (run row27662Orientation.signs 32 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175)) = box27662_10_gram12_run64 := by decide +kernel

private def box27662_10_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram12_run64.bind (run row27662Orientation.signs 6 0xb3a7a3b5b395ba75b39495a3))).map Grid.toRows)
private def box27662_10_gram12_run96 : Option (Grid 12) := box27662_10_gram12_run96Rows.map Grid.ofRows
private theorem box27662_10_gram12_run96_eq : (box27662_10_gram12_run64.bind (run row27662Orientation.signs 6 0xb3a7a3b5b395ba75b39495a3)) = box27662_10_gram12_run96 := by decide +kernel

private theorem box27662_10_gram12_run : box27662_10_gram10_right.bind (run row27662Orientation.signs 102 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175b593b193975376b2b352a971405198409540b5a8a475ba73b073a7535043a982b3524051532143509840b5a88073925350436152857154714371527197417031) = box27662_10_gram12_run96 :=
  run_from_eq row27662Orientation.signs 32 70 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175b593b193975376b2b352a971405198409540b5a8a475ba73b073a7535043a982b3524051532143509840b5a88073925350436152857154714371527197417031 box27662_10_gram12_run0_eq (run_from_eq row27662Orientation.signs 32 38 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175 box27662_10_gram12_run32_eq (run_from_eq row27662Orientation.signs 32 6 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175 box27662_10_gram12_run64_eq (box27662_10_gram12_run96_eq)))

def box27662_10_gram12 : Tree 12 := .close 102 0xb3a7a3b5b395ba75b39495a3b593a751b3214350954043b9a3b8a1b8b4a8b276a475b175a175b394b19495a3b5935043a78140517621b321b490435043b9a9b8a1b8b4a861b7b276a475b175b194b094b5935043a781b0717621b321984043b9a1b8b4a861b7b276b175b19495a3ba93b59376b2b352b2819540a9b8b5a8b4a8b497b197b276ba75a975b175b593b193975376b2b352a971405198409540b5a8a475ba73b073a7535043a982b3524051532143509840b5a88073925350436152857154714371527197417031
private theorem box27662_10_gram12_checked : box27662_10_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27662_10_gram12_run (by decide +kernel)

def box27662_10_gram10 : Tree 12 := .split 28 0x703250213210ba738273a75395402130321085215321213032102130321021303210a175b083987395738273917321738073a75332717031 1 7 (-81005383912853) box27662_10_gram11 box27662_10_gram12
private theorem box27662_10_gram10_checked : box27662_10_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27662_10_gram10_run box27662_10_gram10_left_eq box27662_10_gram10_right_eq box27662_10_gram11_checked box27662_10_gram12_checked

def box27662_10_gram8 : Tree 12 := .split 1 0x5471 3 7 (95818242043254) box27662_10_gram9 box27662_10_gram10
private theorem box27662_10_gram8_checked : box27662_10_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_10_gram8_run box27662_10_gram8_left_eq box27662_10_gram8_right_eq box27662_10_gram9_checked box27662_10_gram10_checked

def box27662_10_gram6 : Tree 12 := .split 5 0x50212130321021303271 1 7 (-92325316922573) box27662_10_gram7 box27662_10_gram8
private theorem box27662_10_gram6_checked : box27662_10_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_10_gram6_run box27662_10_gram6_left_eq box27662_10_gram6_right_eq box27662_10_gram7_checked box27662_10_gram8_checked

def box27662_10_gram4 : Tree 12 := .split 5 0xb187a475a78154718271 3 7 (73411554828950) box27662_10_gram5 box27662_10_gram6
private theorem box27662_10_gram4_checked : box27662_10_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_10_gram4_run box27662_10_gram4_left_eq box27662_10_gram4_right_eq box27662_10_gram5_checked box27662_10_gram6_checked

private def box27662_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram3_right.bind (run row27662Orientation.signs 7 0x5471715454717154547171545471))).map Grid.toRows)
private def box27662_10_gram13_run0 : Option (Grid 12) := box27662_10_gram13_run0Rows.map Grid.ofRows
private theorem box27662_10_gram13_run0_eq : (box27662_10_gram3_right.bind (run row27662Orientation.signs 7 0x5471715454717154547171545471)) = box27662_10_gram13_run0 := by decide +kernel

private theorem box27662_10_gram13_run : box27662_10_gram3_right.bind (run row27662Orientation.signs 7 0x5471715454717154547171545471) = box27662_10_gram13_run0 :=
  box27662_10_gram13_run0_eq

def box27662_10_gram13 : Tree 12 := .close 7 0x5471715454717154547171545471
private theorem box27662_10_gram13_checked : box27662_10_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27662_10_gram13_run (by decide +kernel)

def box27662_10_gram3 : Tree 12 := .split 1 0xb387 1 7 (-69685450903132) box27662_10_gram4 box27662_10_gram13
private theorem box27662_10_gram3_checked : box27662_10_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_10_gram3_run box27662_10_gram3_left_eq box27662_10_gram3_right_eq box27662_10_gram4_checked box27662_10_gram13_checked

private def box27662_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram2_right.bind (run row27662Orientation.signs 15 0x4051502121303210b593b19395412130b39732755094957354739173a753))).map Grid.toRows)
private def box27662_10_gram14_run0 : Option (Grid 12) := box27662_10_gram14_run0Rows.map Grid.ofRows
private theorem box27662_10_gram14_run0_eq : (box27662_10_gram2_right.bind (run row27662Orientation.signs 15 0x4051502121303210b593b19395412130b39732755094957354739173a753)) = box27662_10_gram14_run0 := by decide +kernel

private theorem box27662_10_gram14_run : box27662_10_gram2_right.bind (run row27662Orientation.signs 15 0x4051502121303210b593b19395412130b39732755094957354739173a753) = box27662_10_gram14_run0 :=
  box27662_10_gram14_run0_eq

private def box27662_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram14_run0 0 0 1 7 (-69685450903132) false).map Grid.toRows)
private def box27662_10_gram14_left : Option (Grid 12) := box27662_10_gram14_leftRows.map Grid.ofRows
private theorem box27662_10_gram14_left_eq : splitChild? row27662Orientation.signs box27662_10_gram14_run0 0 0 1 7 (-69685450903132) false = box27662_10_gram14_left := by decide +kernel

private def box27662_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_10_gram14_run0 0 0 1 7 (-69685450903132) true).map Grid.toRows)
private def box27662_10_gram14_right : Option (Grid 12) := box27662_10_gram14_rightRows.map Grid.ofRows
private theorem box27662_10_gram14_right_eq : splitChild? row27662Orientation.signs box27662_10_gram14_run0 0 0 1 7 (-69685450903132) true = box27662_10_gram14_right := by decide +kernel

private def box27662_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram14_left.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_10_gram15_run0 : Option (Grid 12) := box27662_10_gram15_run0Rows.map Grid.ofRows
private theorem box27662_10_gram15_run0_eq : (box27662_10_gram14_left.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_10_gram15_run0 := by decide +kernel

private theorem box27662_10_gram15_run : box27662_10_gram14_left.bind (run row27662Orientation.signs 2 0x31203271) = box27662_10_gram15_run0 :=
  box27662_10_gram15_run0_eq

def box27662_10_gram15 : Tree 12 := .close 2 0x31203271
private theorem box27662_10_gram15_checked : box27662_10_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27662_10_gram15_run (by decide +kernel)

private def box27662_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_10_gram14_right.bind (run row27662Orientation.signs 26 0xb19797b5b795b17551747154917354719541b5a8b597975491547154ba718571547195418541b197a17597549154715454719540))).map Grid.toRows)
private def box27662_10_gram16_run0 : Option (Grid 12) := box27662_10_gram16_run0Rows.map Grid.ofRows
private theorem box27662_10_gram16_run0_eq : (box27662_10_gram14_right.bind (run row27662Orientation.signs 26 0xb19797b5b795b17551747154917354719541b5a8b597975491547154ba718571547195418541b197a17597549154715454719540)) = box27662_10_gram16_run0 := by decide +kernel

private theorem box27662_10_gram16_run : box27662_10_gram14_right.bind (run row27662Orientation.signs 26 0xb19797b5b795b17551747154917354719541b5a8b597975491547154ba718571547195418541b197a17597549154715454719540) = box27662_10_gram16_run0 :=
  box27662_10_gram16_run0_eq

def box27662_10_gram16 : Tree 12 := .close 26 0xb19797b5b795b17551747154917354719541b5a8b597975491547154ba718571547195418541b197a17597549154715454719540
private theorem box27662_10_gram16_checked : box27662_10_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27662_10_gram16_run (by decide +kernel)

def box27662_10_gram14 : Tree 12 := .split 15 0x4051502121303210b593b19395412130b39732755094957354739173a753 1 7 (-69685450903132) box27662_10_gram15 box27662_10_gram16
private theorem box27662_10_gram14_checked : box27662_10_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_10_gram14_run box27662_10_gram14_left_eq box27662_10_gram14_right_eq box27662_10_gram15_checked box27662_10_gram16_checked

def box27662_10_gram2 : Tree 12 := .split 1 0x9574 3 7 (118224929257558) box27662_10_gram3 box27662_10_gram14
private theorem box27662_10_gram2_checked : box27662_10_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_10_gram2_run box27662_10_gram2_left_eq box27662_10_gram2_right_eq box27662_10_gram3_checked box27662_10_gram14_checked

def box27662_10_gram0 : Tree 12 := .split 10 0xb576b27697b476b2b2767184a152a05243909240 1 7 (-114965182942013) box27662_10_gram1 box27662_10_gram2
private theorem box27662_10_gram0_checked : box27662_10_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_10_start = true :=
  Tree.checkToFrom_split_eq box27662_10_gram0_run box27662_10_gram0_left_eq box27662_10_gram0_right_eq box27662_10_gram1_checked box27662_10_gram2_checked

def box27662_10 : CoherenceTree 12 := .box box27662_10_gram0

theorem box27662_10_checked : box27662_10.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27662_10_gram0)
    box27662_10_start_eq box27662_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
