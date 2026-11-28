module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram1_right.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329693219162a1948194))).map Grid.toRows)
private def box5674_6_gram59_run0 : Option (Grid 12) := box5674_6_gram59_run0Rows.map Grid.ofRows
private theorem box5674_6_gram59_run0_eq : (box5674_6_gram1_right.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329693219162a1948194)) = box5674_6_gram59_run0 := by decide +kernel

private def box5674_6_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_run0.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210))).map Grid.toRows)
private def box5674_6_gram59_run8 : Option (Grid 12) := box5674_6_gram59_run8Rows.map Grid.ofRows
private theorem box5674_6_gram59_run8_eq : (box5674_6_gram59_run0.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210)) = box5674_6_gram59_run8 := by decide +kernel

private def box5674_6_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_run8.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_6_gram59_run16 : Option (Grid 12) := box5674_6_gram59_run16Rows.map Grid.ofRows
private theorem box5674_6_gram59_run16_eq : (box5674_6_gram59_run8.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_6_gram59_run16 := by decide +kernel

private def box5674_6_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_run16.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_6_gram59_run24 : Option (Grid 12) := box5674_6_gram59_run24Rows.map Grid.ofRows
private theorem box5674_6_gram59_run24_eq : (box5674_6_gram59_run16.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_6_gram59_run24 := by decide +kernel

private def box5674_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_run24.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram59_run32 : Option (Grid 12) := box5674_6_gram59_run32Rows.map Grid.ofRows
private theorem box5674_6_gram59_run32_eq : (box5674_6_gram59_run24.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210)) = box5674_6_gram59_run32 := by decide +kernel

private def box5674_6_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_run32.bind (run row5674Orientation.signs 7 0x3296916293212130321032969162))).map Grid.toRows)
private def box5674_6_gram59_run40 : Option (Grid 12) := box5674_6_gram59_run40Rows.map Grid.ofRows
private theorem box5674_6_gram59_run40_eq : (box5674_6_gram59_run32.bind (run row5674Orientation.signs 7 0x3296916293212130321032969162)) = box5674_6_gram59_run40 := by decide +kernel

private theorem box5674_6_gram59_run : box5674_6_gram1_right.bind (run row5674Orientation.signs 47 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329693219162a1948194) = box5674_6_gram59_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329693219162a1948194 box5674_6_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 31 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210 box5674_6_gram59_run8_eq (run_from_eq row5674Orientation.signs 8 23 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_6_gram59_run16_eq (run_from_eq row5674Orientation.signs 8 15 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_6_gram59_run24_eq (run_from_eq row5674Orientation.signs 8 7 0x329691629321213032103296916293212130321032969162932121303210 box5674_6_gram59_run32_eq (box5674_6_gram59_run40_eq)))))

private def box5674_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram59_run40 0 0 7 9 (-159796477886777) false).map Grid.toRows)
private def box5674_6_gram59_left : Option (Grid 12) := box5674_6_gram59_leftRows.map Grid.ofRows
private theorem box5674_6_gram59_left_eq : splitChild? row5674Orientation.signs box5674_6_gram59_run40 0 0 7 9 (-159796477886777) false = box5674_6_gram59_left := by decide +kernel

private def box5674_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram59_run40 0 0 7 9 (-159796477886777) true).map Grid.toRows)
private def box5674_6_gram59_right : Option (Grid 12) := box5674_6_gram59_rightRows.map Grid.ofRows
private theorem box5674_6_gram59_right_eq : splitChild? row5674Orientation.signs box5674_6_gram59_run40 0 0 7 9 (-159796477886777) true = box5674_6_gram59_right := by decide +kernel

private def box5674_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_left.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210))).map Grid.toRows)
private def box5674_6_gram60_run0 : Option (Grid 12) := box5674_6_gram60_run0Rows.map Grid.ofRows
private theorem box5674_6_gram60_run0_eq : (box5674_6_gram59_left.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210)) = box5674_6_gram60_run0 := by decide +kernel

private def box5674_6_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run0.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_6_gram60_run8 : Option (Grid 12) := box5674_6_gram60_run8Rows.map Grid.ofRows
private theorem box5674_6_gram60_run8_eq : (box5674_6_gram60_run0.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_6_gram60_run8 := by decide +kernel

private def box5674_6_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run8.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b29391629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_6_gram60_run16 : Option (Grid 12) := box5674_6_gram60_run16Rows.map Grid.ofRows
private theorem box5674_6_gram60_run16_eq : (box5674_6_gram60_run8.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b29391629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_6_gram60_run16 := by decide +kernel

private def box5674_6_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run16.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b293916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_6_gram60_run24 : Option (Grid 12) := box5674_6_gram60_run24Rows.map Grid.ofRows
private theorem box5674_6_gram60_run24_eq : (box5674_6_gram60_run16.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b293916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_6_gram60_run24 := by decide +kernel

private def box5674_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run24.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram60_run32 : Option (Grid 12) := box5674_6_gram60_run32Rows.map Grid.ofRows
private theorem box5674_6_gram60_run32_eq : (box5674_6_gram60_run24.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210)) = box5674_6_gram60_run32 := by decide +kernel

private def box5674_6_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run32.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b29391629321213032103296916293212130321032969362916293212130321032969162))).map Grid.toRows)
private def box5674_6_gram60_run40 : Option (Grid 12) := box5674_6_gram60_run40Rows.map Grid.ofRows
private theorem box5674_6_gram60_run40_eq : (box5674_6_gram60_run32.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b29391629321213032103296916293212130321032969362916293212130321032969162)) = box5674_6_gram60_run40 := by decide +kernel

private def box5674_6_gram60_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run40.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b293916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram60_run48 : Option (Grid 12) := box5674_6_gram60_run48Rows.map Grid.ofRows
private theorem box5674_6_gram60_run48_eq : (box5674_6_gram60_run40.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b293916293212130321032969162932121303210)) = box5674_6_gram60_run48 := by decide +kernel

private def box5674_6_gram60_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run48.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162))).map Grid.toRows)
private def box5674_6_gram60_run56 : Option (Grid 12) := box5674_6_gram60_run56Rows.map Grid.ofRows
private theorem box5674_6_gram60_run56_eq : (box5674_6_gram60_run48.bind (run row5674Orientation.signs 8 0x95b8b498a3973296b29393629162b9329321213032103296b2939162)) = box5674_6_gram60_run56 := by decide +kernel

private def box5674_6_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_run56.bind (run row5674Orientation.signs 6 0x95b8b498a3973296b2939362))).map Grid.toRows)
private def box5674_6_gram60_run64 : Option (Grid 12) := box5674_6_gram60_run64Rows.map Grid.ofRows
private theorem box5674_6_gram60_run64_eq : (box5674_6_gram60_run56.bind (run row5674Orientation.signs 6 0x95b8b498a3973296b2939362)) = box5674_6_gram60_run64 := by decide +kernel

private theorem box5674_6_gram60_run : box5674_6_gram59_left.bind (run row5674Orientation.signs 70 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210) = box5674_6_gram60_run64 :=
  run_from_eq row5674Orientation.signs 8 62 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210 box5674_6_gram60_run0_eq (run_from_eq row5674Orientation.signs 8 54 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_6_gram60_run8_eq (run_from_eq row5674Orientation.signs 8 46 0x95b8b498a3973296b29393629162b9329321213032103296b29391629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_6_gram60_run16_eq (run_from_eq row5674Orientation.signs 8 38 0x95b8b498a3973296b29393629162b9329321213032103296b293916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_6_gram60_run24_eq (run_from_eq row5674Orientation.signs 8 30 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210 box5674_6_gram60_run32_eq (run_from_eq row5674Orientation.signs 8 22 0x95b8b498a3973296b29393629162b9329321213032103296b29391629321213032103296916293212130321032969362916293212130321032969162 box5674_6_gram60_run40_eq (run_from_eq row5674Orientation.signs 8 14 0x95b8b498a3973296b29393629162b9329321213032103296b293916293212130321032969162932121303210 box5674_6_gram60_run48_eq (run_from_eq row5674Orientation.signs 8 6 0x95b8b498a3973296b29393629162b9329321213032103296b2939162 box5674_6_gram60_run56_eq (box5674_6_gram60_run64_eq))))))))

private def box5674_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram60_run64 0 0 3 9 (-98509921707533) false).map Grid.toRows)
private def box5674_6_gram60_left : Option (Grid 12) := box5674_6_gram60_leftRows.map Grid.ofRows
private theorem box5674_6_gram60_left_eq : splitChild? row5674Orientation.signs box5674_6_gram60_run64 0 0 3 9 (-98509921707533) false = box5674_6_gram60_left := by decide +kernel

private def box5674_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram60_run64 0 0 3 9 (-98509921707533) true).map Grid.toRows)
private def box5674_6_gram60_right : Option (Grid 12) := box5674_6_gram60_rightRows.map Grid.ofRows
private theorem box5674_6_gram60_right_eq : splitChild? row5674Orientation.signs box5674_6_gram60_run64 0 0 3 9 (-98509921707533) true = box5674_6_gram60_right := by decide +kernel

private def box5674_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_left.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a29372937193b162b93291324391932121303210))).map Grid.toRows)
private def box5674_6_gram61_run0 : Option (Grid 12) := box5674_6_gram61_run0Rows.map Grid.ofRows
private theorem box5674_6_gram61_run0_eq : (box5674_6_gram60_left.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a29372937193b162b93291324391932121303210)) = box5674_6_gram61_run0 := by decide +kernel

private def box5674_6_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram61_run0.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a2937293))).map Grid.toRows)
private def box5674_6_gram61_run8 : Option (Grid 12) := box5674_6_gram61_run8Rows.map Grid.ofRows
private theorem box5674_6_gram61_run8_eq : (box5674_6_gram61_run0.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a2937293)) = box5674_6_gram61_run8 := by decide +kernel

private def box5674_6_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram61_run8.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295))).map Grid.toRows)
private def box5674_6_gram61_run16 : Option (Grid 12) := box5674_6_gram61_run16Rows.map Grid.ofRows
private theorem box5674_6_gram61_run16_eq : (box5674_6_gram61_run8.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295)) = box5674_6_gram61_run16 := by decide +kernel

private def box5674_6_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram61_run16.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031))).map Grid.toRows)
private def box5674_6_gram61_run24 : Option (Grid 12) := box5674_6_gram61_run24Rows.map Grid.ofRows
private theorem box5674_6_gram61_run24_eq : (box5674_6_gram61_run16.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031)) = box5674_6_gram61_run24 := by decide +kernel

private def box5674_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram61_run24.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062))).map Grid.toRows)
private def box5674_6_gram61_run32 : Option (Grid 12) := box5674_6_gram61_run32Rows.map Grid.ofRows
private theorem box5674_6_gram61_run32_eq : (box5674_6_gram61_run24.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062)) = box5674_6_gram61_run32 := by decide +kernel

private def box5674_6_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram61_run32.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184))).map Grid.toRows)
private def box5674_6_gram61_run40 : Option (Grid 12) := box5674_6_gram61_run40Rows.map Grid.ofRows
private theorem box5674_6_gram61_run40_eq : (box5674_6_gram61_run32.bind (run row5674Orientation.signs 8 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184)) = box5674_6_gram61_run40 := by decide +kernel

private def box5674_6_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram61_run40.bind (run row5674Orientation.signs 7 0xb1848192b162b4918291b261b941))).map Grid.toRows)
private def box5674_6_gram61_run48 : Option (Grid 12) := box5674_6_gram61_run48Rows.map Grid.ofRows
private theorem box5674_6_gram61_run48_eq : (box5674_6_gram61_run40.bind (run row5674Orientation.signs 7 0xb1848192b162b4918291b261b941)) = box5674_6_gram61_run48 := by decide +kernel

private theorem box5674_6_gram61_run : box5674_6_gram60_left.bind (run row5674Orientation.signs 55 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a29372937193b162b93291324391932121303210) = box5674_6_gram61_run48 :=
  run_from_eq row5674Orientation.signs 8 47 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a29372937193b162b93291324391932121303210 box5674_6_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 39 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a2937293 box5674_6_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 31 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295 box5674_6_gram61_run16_eq (run_from_eq row5674Orientation.signs 8 23 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031 box5674_6_gram61_run24_eq (run_from_eq row5674Orientation.signs 8 15 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062 box5674_6_gram61_run32_eq (run_from_eq row5674Orientation.signs 8 7 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184 box5674_6_gram61_run40_eq (box5674_6_gram61_run48_eq))))))

def box5674_6_gram61 : Tree 12 := .close 55 0xb1848192b162b4918291b261b9418241b9219870b430213042103296b184b0748074b2a3ba93b7938192b162b062b93291326032b4714071804190314031932121303210a3978297b3963296a295b194a2b371b3ba93b793b293a29372937193b162b93291324391932121303210
private theorem box5674_6_gram61_checked : box5674_6_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram61_run (by decide +kernel)

private def box5674_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram60_right.bind (run row5674Orientation.signs 8 0x21a3a3b2a1b2ba32a132b2612130a3973296a295b194a2b3ba93b293b162b932))).map Grid.toRows)
private def box5674_6_gram62_run0 : Option (Grid 12) := box5674_6_gram62_run0Rows.map Grid.ofRows
private theorem box5674_6_gram62_run0_eq : (box5674_6_gram60_right.bind (run row5674Orientation.signs 8 0x21a3a3b2a1b2ba32a132b2612130a3973296a295b194a2b3ba93b293b162b932)) = box5674_6_gram62_run0 := by decide +kernel

private def box5674_6_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram62_run0.bind (run row5674Orientation.signs 8 0x21a3a3b2a1b2ba32a132b2612130a397))).map Grid.toRows)
private def box5674_6_gram62_run8 : Option (Grid 12) := box5674_6_gram62_run8Rows.map Grid.ofRows
private theorem box5674_6_gram62_run8_eq : (box5674_6_gram62_run0.bind (run row5674Orientation.signs 8 0x21a3a3b2a1b2ba32a132b2612130a397)) = box5674_6_gram62_run8 := by decide +kernel

private theorem box5674_6_gram62_run : box5674_6_gram60_right.bind (run row5674Orientation.signs 16 0x21a3a3b2a1b2ba32a132b2612130a3973296a295b194a2b3ba93b293b162b932) = box5674_6_gram62_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x21a3a3b2a1b2ba32a132b2612130a3973296a295b194a2b3ba93b293b162b932 box5674_6_gram62_run0_eq (box5674_6_gram62_run8_eq)

def box5674_6_gram62 : Tree 12 := .close 16 0x21a3a3b2a1b2ba32a132b2612130a3973296a295b194a2b3ba93b293b162b932
private theorem box5674_6_gram62_checked : box5674_6_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram62_run (by decide +kernel)

def box5674_6_gram60 : Tree 12 := .split 70 0x95b8b498a3973296b29393629162b9329321213032103296b2939162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210 3 9 (-98509921707533) box5674_6_gram61 box5674_6_gram62
private theorem box5674_6_gram60_checked : box5674_6_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram60_run box5674_6_gram60_left_eq box5674_6_gram60_right_eq box5674_6_gram61_checked box5674_6_gram62_checked

private def box5674_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram59_right.bind (run row5674Orientation.signs 8 0x53a7a3973296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram63_run0 : Option (Grid 12) := box5674_6_gram63_run0Rows.map Grid.ofRows
private theorem box5674_6_gram63_run0_eq : (box5674_6_gram59_right.bind (run row5674Orientation.signs 8 0x53a7a3973296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_6_gram63_run0 := by decide +kernel

private def box5674_6_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram63_run0.bind (run row5674Orientation.signs 8 0x53a7a39732969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_6_gram63_run8 : Option (Grid 12) := box5674_6_gram63_run8Rows.map Grid.ofRows
private theorem box5674_6_gram63_run8_eq : (box5674_6_gram63_run0.bind (run row5674Orientation.signs 8 0x53a7a39732969162932121303210329691629321213032103296916293212130321032969162)) = box5674_6_gram63_run8 := by decide +kernel

private def box5674_6_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram63_run8.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_6_gram63_run16 : Option (Grid 12) := box5674_6_gram63_run16Rows.map Grid.ofRows
private theorem box5674_6_gram63_run16_eq : (box5674_6_gram63_run8.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130)) = box5674_6_gram63_run16 := by decide +kernel

private def box5674_6_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram63_run16.bind (run row5674Orientation.signs 3 0x53a7a3973296))).map Grid.toRows)
private def box5674_6_gram63_run24 : Option (Grid 12) := box5674_6_gram63_run24Rows.map Grid.ofRows
private theorem box5674_6_gram63_run24_eq : (box5674_6_gram63_run16.bind (run row5674Orientation.signs 3 0x53a7a3973296)) = box5674_6_gram63_run24 := by decide +kernel

private theorem box5674_6_gram63_run : box5674_6_gram59_right.bind (run row5674Orientation.signs 27 0x53a7a3973296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_6_gram63_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x53a7a3973296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_6_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x53a7a39732969162932121303210329691629321213032103296916293212130321032969162 box5674_6_gram63_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x53a7a397329691629321213032103296916293212130 box5674_6_gram63_run16_eq (box5674_6_gram63_run24_eq)))

private def box5674_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram63_run24 0 0 3 9 (-98509921707533) false).map Grid.toRows)
private def box5674_6_gram63_left : Option (Grid 12) := box5674_6_gram63_leftRows.map Grid.ofRows
private theorem box5674_6_gram63_left_eq : splitChild? row5674Orientation.signs box5674_6_gram63_run24 0 0 3 9 (-98509921707533) false = box5674_6_gram63_left := by decide +kernel

private def box5674_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram63_run24 0 0 3 9 (-98509921707533) true).map Grid.toRows)
private def box5674_6_gram63_right : Option (Grid 12) := box5674_6_gram63_rightRows.map Grid.ofRows
private theorem box5674_6_gram63_right_eq : splitChild? row5674Orientation.signs box5674_6_gram63_run24 0 0 3 9 (-98509921707533) true = box5674_6_gram63_right := by decide +kernel

private def box5674_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram63_left.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b93291324091903193212130321032969132932121303210))).map Grid.toRows)
private def box5674_6_gram64_run0 : Option (Grid 12) := box5674_6_gram64_run0Rows.map Grid.ofRows
private theorem box5674_6_gram64_run0_eq : (box5674_6_gram63_left.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b93291324091903193212130321032969132932121303210)) = box5674_6_gram64_run0 := by decide +kernel

private def box5674_6_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram64_run0.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b932913240919031))).map Grid.toRows)
private def box5674_6_gram64_run8 : Option (Grid 12) := box5674_6_gram64_run8Rows.map Grid.ofRows
private theorem box5674_6_gram64_run8_eq : (box5674_6_gram64_run0.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b932913240919031)) = box5674_6_gram64_run8 := by decide +kernel

private def box5674_6_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram64_run8.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b29364929132429193214290))).map Grid.toRows)
private def box5674_6_gram64_run16 : Option (Grid 12) := box5674_6_gram64_run16Rows.map Grid.ofRows
private theorem box5674_6_gram64_run16_eq : (box5674_6_gram64_run8.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b29364929132429193214290)) = box5674_6_gram64_run16 := by decide +kernel

private def box5674_6_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram64_run16.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210))).map Grid.toRows)
private def box5674_6_gram64_run24 : Option (Grid 12) := box5674_6_gram64_run24Rows.map Grid.ofRows
private theorem box5674_6_gram64_run24_eq : (box5674_6_gram64_run16.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210)) = box5674_6_gram64_run24 := by decide +kernel

private def box5674_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram64_run24.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b2914291932121303210))).map Grid.toRows)
private def box5674_6_gram64_run32 : Option (Grid 12) := box5674_6_gram64_run32Rows.map Grid.ofRows
private theorem box5674_6_gram64_run32_eq : (box5674_6_gram64_run24.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b2914291932121303210)) = box5674_6_gram64_run32 := by decide +kernel

private def box5674_6_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram64_run32.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492))).map Grid.toRows)
private def box5674_6_gram64_run40 : Option (Grid 12) := box5674_6_gram64_run40Rows.map Grid.ofRows
private theorem box5674_6_gram64_run40_eq : (box5674_6_gram64_run32.bind (run row5674Orientation.signs 8 0x321021b6b194b941b92121303210b4963296b1946492)) = box5674_6_gram64_run40 := by decide +kernel

private def box5674_6_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram64_run40.bind (run row5674Orientation.signs 3 0x321021b6b194))).map Grid.toRows)
private def box5674_6_gram64_run48 : Option (Grid 12) := box5674_6_gram64_run48Rows.map Grid.ofRows
private theorem box5674_6_gram64_run48_eq : (box5674_6_gram64_run40.bind (run row5674Orientation.signs 3 0x321021b6b194)) = box5674_6_gram64_run48 := by decide +kernel

private theorem box5674_6_gram64_run : box5674_6_gram63_left.bind (run row5674Orientation.signs 51 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b93291324091903193212130321032969132932121303210) = box5674_6_gram64_run48 :=
  run_from_eq row5674Orientation.signs 8 43 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b93291324091903193212130321032969132932121303210 box5674_6_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 35 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b932913240919031 box5674_6_gram64_run8_eq (run_from_eq row5674Orientation.signs 8 27 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b29364929132429193214290 box5674_6_gram64_run16_eq (run_from_eq row5674Orientation.signs 8 19 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210 box5674_6_gram64_run24_eq (run_from_eq row5674Orientation.signs 8 11 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b2914291932121303210 box5674_6_gram64_run32_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b6b194b941b92121303210b4963296b1946492 box5674_6_gram64_run40_eq (box5674_6_gram64_run48_eq))))))

def box5674_6_gram64 : Tree 12 := .close 51 0x321021b6b194b941b92121303210b4963296b1946492b162b9329132b29142919321213032103296b194b162b9329132932121303210b4963296b293649291324291932142902130421032103296b93291324091903193212130321032969132932121303210
private theorem box5674_6_gram64_checked : box5674_6_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram64_run (by decide +kernel)

private def box5674_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram63_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a29595b3a2b3ba93b29392639362b9323210))).map Grid.toRows)
private def box5674_6_gram65_run0 : Option (Grid 12) := box5674_6_gram65_run0Rows.map Grid.ofRows
private theorem box5674_6_gram65_run0_eq : (box5674_6_gram63_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a29595b3a2b3ba93b29392639362b9323210)) = box5674_6_gram65_run0 := by decide +kernel

private def box5674_6_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram65_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a295))).map Grid.toRows)
private def box5674_6_gram65_run8 : Option (Grid 12) := box5674_6_gram65_run8Rows.map Grid.ofRows
private theorem box5674_6_gram65_run8_eq : (box5674_6_gram65_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a295)) = box5674_6_gram65_run8 := by decide +kernel

private def box5674_6_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram65_run8.bind (run row5674Orientation.signs 3 0x92a5a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram65_run16 : Option (Grid 12) := box5674_6_gram65_run16Rows.map Grid.ofRows
private theorem box5674_6_gram65_run16_eq : (box5674_6_gram65_run8.bind (run row5674Orientation.signs 3 0x92a5a2b3b2a3)) = box5674_6_gram65_run16 := by decide +kernel

private theorem box5674_6_gram65_run : box5674_6_gram63_right.bind (run row5674Orientation.signs 19 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a29595b3a2b3ba93b29392639362b9323210) = box5674_6_gram65_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a29595b3a2b3ba93b29392639362b9323210 box5674_6_gram65_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a295 box5674_6_gram65_run8_eq (box5674_6_gram65_run16_eq))

def box5674_6_gram65 : Tree 12 := .close 19 0x92a5a2b3b2a39263a3b2b3a29362ba32a3973296a29595b3a2b3ba93b29392639362b9323210
private theorem box5674_6_gram65_checked : box5674_6_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram65_run (by decide +kernel)

def box5674_6_gram63 : Tree 12 := .split 27 0x53a7a3973296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-98509921707533) box5674_6_gram64 box5674_6_gram65
private theorem box5674_6_gram63_checked : box5674_6_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram63_run box5674_6_gram63_left_eq box5674_6_gram63_right_eq box5674_6_gram64_checked box5674_6_gram65_checked

def box5674_6_gram59 : Tree 12 := .split 47 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329693219162a1948194 7 9 (-159796477886777) box5674_6_gram60 box5674_6_gram63
theorem box5674_6_gram59_checked : box5674_6_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram59_run box5674_6_gram59_left_eq box5674_6_gram59_right_eq box5674_6_gram60_checked box5674_6_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
