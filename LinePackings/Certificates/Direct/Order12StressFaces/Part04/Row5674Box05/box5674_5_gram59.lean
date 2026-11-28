module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram1_right.bind (run row5674Orientation.signs 8 0x32969321213032103296932121303210329691629321213032103296916293212130321032969321213032103296932121303296932191628194))).map Grid.toRows)
private def box5674_5_gram59_run0 : Option (Grid 12) := box5674_5_gram59_run0Rows.map Grid.ofRows
private theorem box5674_5_gram59_run0_eq : (box5674_5_gram1_right.bind (run row5674Orientation.signs 8 0x32969321213032103296932121303210329691629321213032103296916293212130321032969321213032103296932121303296932191628194)) = box5674_5_gram59_run0 := by decide +kernel

private def box5674_5_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram59_run0.bind (run row5674Orientation.signs 8 0x329693212130321032969321213032103296916293212130321032969162932121303210329693212130))).map Grid.toRows)
private def box5674_5_gram59_run8 : Option (Grid 12) := box5674_5_gram59_run8Rows.map Grid.ofRows
private theorem box5674_5_gram59_run8_eq : (box5674_5_gram59_run0.bind (run row5674Orientation.signs 8 0x329693212130321032969321213032103296916293212130321032969162932121303210329693212130)) = box5674_5_gram59_run8 := by decide +kernel

private def box5674_5_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram59_run8.bind (run row5674Orientation.signs 8 0x3296932121303210329693212130321032969162932121303210))).map Grid.toRows)
private def box5674_5_gram59_run16 : Option (Grid 12) := box5674_5_gram59_run16Rows.map Grid.ofRows
private theorem box5674_5_gram59_run16_eq : (box5674_5_gram59_run8.bind (run row5674Orientation.signs 8 0x3296932121303210329693212130321032969162932121303210)) = box5674_5_gram59_run16 := by decide +kernel

private def box5674_5_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram59_run16.bind (run row5674Orientation.signs 5 0x32969321213032103296))).map Grid.toRows)
private def box5674_5_gram59_run24 : Option (Grid 12) := box5674_5_gram59_run24Rows.map Grid.ofRows
private theorem box5674_5_gram59_run24_eq : (box5674_5_gram59_run16.bind (run row5674Orientation.signs 5 0x32969321213032103296)) = box5674_5_gram59_run24 := by decide +kernel

private theorem box5674_5_gram59_run : box5674_5_gram1_right.bind (run row5674Orientation.signs 29 0x32969321213032103296932121303210329691629321213032103296916293212130321032969321213032103296932121303296932191628194) = box5674_5_gram59_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x32969321213032103296932121303210329691629321213032103296916293212130321032969321213032103296932121303296932191628194 box5674_5_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x329693212130321032969321213032103296916293212130321032969162932121303210329693212130 box5674_5_gram59_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x3296932121303210329693212130321032969162932121303210 box5674_5_gram59_run16_eq (box5674_5_gram59_run24_eq)))

private def box5674_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram59_run24 0 0 7 9 (-159249262494504) false).map Grid.toRows)
private def box5674_5_gram59_left : Option (Grid 12) := box5674_5_gram59_leftRows.map Grid.ofRows
private theorem box5674_5_gram59_left_eq : splitChild? row5674Orientation.signs box5674_5_gram59_run24 0 0 7 9 (-159249262494504) false = box5674_5_gram59_left := by decide +kernel

private def box5674_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram59_run24 0 0 7 9 (-159249262494504) true).map Grid.toRows)
private def box5674_5_gram59_right : Option (Grid 12) := box5674_5_gram59_rightRows.map Grid.ofRows
private theorem box5674_5_gram59_right_eq : splitChild? row5674Orientation.signs box5674_5_gram59_run24 0 0 7 9 (-159249262494504) true = box5674_5_gram59_right := by decide +kernel

private def box5674_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram59_left.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296b29393629162932121303210329693212130321074a932969162932121303210))).map Grid.toRows)
private def box5674_5_gram60_run0 : Option (Grid 12) := box5674_5_gram60_run0Rows.map Grid.ofRows
private theorem box5674_5_gram60_run0_eq : (box5674_5_gram59_left.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296b29393629162932121303210329693212130321074a932969162932121303210)) = box5674_5_gram60_run0 := by decide +kernel

private def box5674_5_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram60_run0.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296b2939362916293212130321032969321))).map Grid.toRows)
private def box5674_5_gram60_run8 : Option (Grid 12) := box5674_5_gram60_run8Rows.map Grid.ofRows
private theorem box5674_5_gram60_run8_eq : (box5674_5_gram60_run0.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296b2939362916293212130321032969321)) = box5674_5_gram60_run8 := by decide +kernel

private def box5674_5_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram60_run8.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296))).map Grid.toRows)
private def box5674_5_gram60_run16 : Option (Grid 12) := box5674_5_gram60_run16Rows.map Grid.ofRows
private theorem box5674_5_gram60_run16_eq : (box5674_5_gram60_run8.bind (run row5674Orientation.signs 8 0x91622130321032969321213032103296)) = box5674_5_gram60_run16 := by decide +kernel

private theorem box5674_5_gram60_run : box5674_5_gram59_left.bind (run row5674Orientation.signs 24 0x91622130321032969321213032103296b29393629162932121303210329693212130321074a932969162932121303210) = box5674_5_gram60_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x91622130321032969321213032103296b29393629162932121303210329693212130321074a932969162932121303210 box5674_5_gram60_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x91622130321032969321213032103296b2939362916293212130321032969321 box5674_5_gram60_run8_eq (box5674_5_gram60_run16_eq))

private def box5674_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram60_run16 0 0 3 9 (-98914739961812) false).map Grid.toRows)
private def box5674_5_gram60_left : Option (Grid 12) := box5674_5_gram60_leftRows.map Grid.ofRows
private theorem box5674_5_gram60_left_eq : splitChild? row5674Orientation.signs box5674_5_gram60_run16 0 0 3 9 (-98914739961812) false = box5674_5_gram60_left := by decide +kernel

private def box5674_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram60_run16 0 0 3 9 (-98914739961812) true).map Grid.toRows)
private def box5674_5_gram60_right : Option (Grid 12) := box5674_5_gram60_rightRows.map Grid.ofRows
private theorem box5674_5_gram60_right_eq : splitChild? row5674Orientation.signs box5674_5_gram60_run16 0 0 3 9 (-98914739961812) true = box5674_5_gram60_right := by decide +kernel

private def box5674_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram60_left.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b2937193b162b93291324391932121303210))).map Grid.toRows)
private def box5674_5_gram61_run0 : Option (Grid 12) := box5674_5_gram61_run0Rows.map Grid.ofRows
private theorem box5674_5_gram61_run0_eq : (box5674_5_gram60_left.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b2937193b162b93291324391932121303210)) = box5674_5_gram61_run0 := by decide +kernel

private def box5674_5_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram61_run0.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b293))).map Grid.toRows)
private def box5674_5_gram61_run8 : Option (Grid 12) := box5674_5_gram61_run8Rows.map Grid.ofRows
private theorem box5674_5_gram61_run8_eq : (box5674_5_gram61_run0.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b293)) = box5674_5_gram61_run8 := by decide +kernel

private def box5674_5_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram61_run8.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b9324391407180419031))).map Grid.toRows)
private def box5674_5_gram61_run16 : Option (Grid 12) := box5674_5_gram61_run16Rows.map Grid.ofRows
private theorem box5674_5_gram61_run16_eq : (box5674_5_gram61_run8.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b9324391407180419031)) = box5674_5_gram61_run16 := by decide +kernel

private def box5674_5_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram61_run16.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a3973296))).map Grid.toRows)
private def box5674_5_gram61_run24 : Option (Grid 12) := box5674_5_gram61_run24Rows.map Grid.ofRows
private theorem box5674_5_gram61_run24_eq : (box5674_5_gram61_run16.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a3973296)) = box5674_5_gram61_run24 := by decide +kernel

private def box5674_5_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram61_run24.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba9381929132829182419321))).map Grid.toRows)
private def box5674_5_gram61_run32 : Option (Grid 12) := box5674_5_gram61_run32Rows.map Grid.ofRows
private theorem box5674_5_gram61_run32_eq : (box5674_5_gram61_run24.bind (run row5674Orientation.signs 8 0x321021b63296b184b2a3ba9381929132829182419321)) = box5674_5_gram61_run32 := by decide +kernel

private def box5674_5_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram61_run32.bind (run row5674Orientation.signs 3 0x321021b63296))).map Grid.toRows)
private def box5674_5_gram61_run40 : Option (Grid 12) := box5674_5_gram61_run40Rows.map Grid.ofRows
private theorem box5674_5_gram61_run40_eq : (box5674_5_gram61_run32.bind (run row5674Orientation.signs 3 0x321021b63296)) = box5674_5_gram61_run40 := by decide +kernel

private theorem box5674_5_gram61_run : box5674_5_gram60_left.bind (run row5674Orientation.signs 43 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b2937193b162b93291324391932121303210) = box5674_5_gram61_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b2937193b162b93291324391932121303210 box5674_5_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 27 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b293 box5674_5_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 19 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b9324391407180419031 box5674_5_gram61_run16_eq (run_from_eq row5674Orientation.signs 8 11 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a3973296 box5674_5_gram61_run24_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b63296b184b2a3ba9381929132829182419321 box5674_5_gram61_run32_eq (box5674_5_gram61_run40_eq)))))

def box5674_5_gram61 : Tree 12 := .close 43 0x321021b63296b184b2a3ba93819291328291824193219870b4704230213042103210a39732968074b793b062b93243914071804190314031932121303210b396329671b3b2937193b162b93291324391932121303210
private theorem box5674_5_gram61_checked : box5674_5_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram61_run (by decide +kernel)

private def box5674_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram60_right.bind (run row5674Orientation.signs 8 0xb194b1629162b9322130b4973296b293b932))).map Grid.toRows)
private def box5674_5_gram62_run0 : Option (Grid 12) := box5674_5_gram62_run0Rows.map Grid.ofRows
private theorem box5674_5_gram62_run0_eq : (box5674_5_gram60_right.bind (run row5674Orientation.signs 8 0xb194b1629162b9322130b4973296b293b932)) = box5674_5_gram62_run0 := by decide +kernel

private def box5674_5_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram62_run0.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_5_gram62_run8 : Option (Grid 12) := box5674_5_gram62_run8Rows.map Grid.ofRows
private theorem box5674_5_gram62_run8_eq : (box5674_5_gram62_run0.bind (run row5674Orientation.signs 1 0xb194)) = box5674_5_gram62_run8 := by decide +kernel

private theorem box5674_5_gram62_run : box5674_5_gram60_right.bind (run row5674Orientation.signs 9 0xb194b1629162b9322130b4973296b293b932) = box5674_5_gram62_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb194b1629162b9322130b4973296b293b932 box5674_5_gram62_run0_eq (box5674_5_gram62_run8_eq)

def box5674_5_gram62 : Tree 12 := .close 9 0xb194b1629162b9322130b4973296b293b932
private theorem box5674_5_gram62_checked : box5674_5_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram62_run (by decide +kernel)

def box5674_5_gram60 : Tree 12 := .split 24 0x91622130321032969321213032103296b29393629162932121303210329693212130321074a932969162932121303210 3 9 (-98914739961812) box5674_5_gram61 box5674_5_gram62
private theorem box5674_5_gram60_checked : box5674_5_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram60_run box5674_5_gram60_left_eq box5674_5_gram60_right_eq box5674_5_gram61_checked box5674_5_gram62_checked

private def box5674_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram59_right.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_5_gram63_run0 : Option (Grid 12) := box5674_5_gram63_run0Rows.map Grid.ofRows
private theorem box5674_5_gram63_run0_eq : (box5674_5_gram59_right.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210)) = box5674_5_gram63_run0 := by decide +kernel

private def box5674_5_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run0.bind (run row5674Orientation.signs 8 0x53a7a3973296916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969162))).map Grid.toRows)
private def box5674_5_gram63_run8 : Option (Grid 12) := box5674_5_gram63_run8Rows.map Grid.ofRows
private theorem box5674_5_gram63_run8_eq : (box5674_5_gram63_run0.bind (run row5674Orientation.signs 8 0x53a7a3973296916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969162)) = box5674_5_gram63_run8 := by decide +kernel

private def box5674_5_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run8.bind (run row5674Orientation.signs 8 0x53a7a39732969162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_5_gram63_run16 : Option (Grid 12) := box5674_5_gram63_run16Rows.map Grid.ofRows
private theorem box5674_5_gram63_run16_eq : (box5674_5_gram63_run8.bind (run row5674Orientation.signs 8 0x53a7a39732969162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_5_gram63_run16 := by decide +kernel

private def box5674_5_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run16.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_5_gram63_run24 : Option (Grid 12) := box5674_5_gram63_run24Rows.map Grid.ofRows
private theorem box5674_5_gram63_run24_eq : (box5674_5_gram63_run16.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_5_gram63_run24 := by decide +kernel

private def box5674_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run24.bind (run row5674Orientation.signs 8 0x53a7a3973296916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_5_gram63_run32 : Option (Grid 12) := box5674_5_gram63_run32Rows.map Grid.ofRows
private theorem box5674_5_gram63_run32_eq : (box5674_5_gram63_run24.bind (run row5674Orientation.signs 8 0x53a7a3973296916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162)) = box5674_5_gram63_run32 := by decide +kernel

private def box5674_5_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run32.bind (run row5674Orientation.signs 8 0x53a7a39732969162932121303210329691629321213032103296936291629321213032103296916293212130))).map Grid.toRows)
private def box5674_5_gram63_run40 : Option (Grid 12) := box5674_5_gram63_run40Rows.map Grid.ofRows
private theorem box5674_5_gram63_run40_eq : (box5674_5_gram63_run32.bind (run row5674Orientation.signs 8 0x53a7a39732969162932121303210329691629321213032103296936291629321213032103296916293212130)) = box5674_5_gram63_run40 := by decide +kernel

private def box5674_5_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run40.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130321032969362))).map Grid.toRows)
private def box5674_5_gram63_run48 : Option (Grid 12) := box5674_5_gram63_run48Rows.map Grid.ofRows
private theorem box5674_5_gram63_run48_eq : (box5674_5_gram63_run40.bind (run row5674Orientation.signs 8 0x53a7a397329691629321213032103296916293212130321032969362)) = box5674_5_gram63_run48 := by decide +kernel

private def box5674_5_gram63_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_run48.bind (run row5674Orientation.signs 6 0x53a7a3973296916293212130))).map Grid.toRows)
private def box5674_5_gram63_run56 : Option (Grid 12) := box5674_5_gram63_run56Rows.map Grid.ofRows
private theorem box5674_5_gram63_run56_eq : (box5674_5_gram63_run48.bind (run row5674Orientation.signs 6 0x53a7a3973296916293212130)) = box5674_5_gram63_run56 := by decide +kernel

private theorem box5674_5_gram63_run : box5674_5_gram59_right.bind (run row5674Orientation.signs 62 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210) = box5674_5_gram63_run56 :=
  run_from_eq row5674Orientation.signs 8 54 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210 box5674_5_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 46 0x53a7a3973296916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969162 box5674_5_gram63_run8_eq (run_from_eq row5674Orientation.signs 8 38 0x53a7a39732969162932121303210329691629321213032103296936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_5_gram63_run16_eq (run_from_eq row5674Orientation.signs 8 30 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_5_gram63_run24_eq (run_from_eq row5674Orientation.signs 8 22 0x53a7a3973296916293212130321032969162932121303210329693629162932121303210329691629321213032103296916293212130321032969162 box5674_5_gram63_run32_eq (run_from_eq row5674Orientation.signs 8 14 0x53a7a39732969162932121303210329691629321213032103296936291629321213032103296916293212130 box5674_5_gram63_run40_eq (run_from_eq row5674Orientation.signs 8 6 0x53a7a397329691629321213032103296916293212130321032969362 box5674_5_gram63_run48_eq (box5674_5_gram63_run56_eq)))))))

private def box5674_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram63_run56 0 0 3 9 (-98914739961812) false).map Grid.toRows)
private def box5674_5_gram63_left : Option (Grid 12) := box5674_5_gram63_leftRows.map Grid.ofRows
private theorem box5674_5_gram63_left_eq : splitChild? row5674Orientation.signs box5674_5_gram63_run56 0 0 3 9 (-98914739961812) false = box5674_5_gram63_left := by decide +kernel

private def box5674_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram63_run56 0 0 3 9 (-98914739961812) true).map Grid.toRows)
private def box5674_5_gram63_right : Option (Grid 12) := box5674_5_gram63_rightRows.map Grid.ofRows
private theorem box5674_5_gram63_right_eq : splitChild? row5674Orientation.signs box5674_5_gram63_run56 0 0 3 9 (-98914739961812) true = box5674_5_gram63_right := by decide +kernel

private def box5674_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_left.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b29391329031403193212130421032103296439193212130321032969132932121303210))).map Grid.toRows)
private def box5674_5_gram64_run0 : Option (Grid 12) := box5674_5_gram64_run0Rows.map Grid.ofRows
private theorem box5674_5_gram64_run0_eq : (box5674_5_gram63_left.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b29391329031403193212130421032103296439193212130321032969132932121303210)) = box5674_5_gram64_run0 := by decide +kernel

private def box5674_5_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run0.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b293913290314031932121304210321032964391))).map Grid.toRows)
private def box5674_5_gram64_run8 : Option (Grid 12) := box5674_5_gram64_run8Rows.map Grid.ofRows
private theorem box5674_5_gram64_run8_eq : (box5674_5_gram64_run0.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b293913290314031932121304210321032964391)) = box5674_5_gram64_run8 := by decide +kernel

private def box5674_5_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run8.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b2939132))).map Grid.toRows)
private def box5674_5_gram64_run16 : Option (Grid 12) := box5674_5_gram64_run16Rows.map Grid.ofRows
private theorem box5674_5_gram64_run16_eq : (box5674_5_gram64_run8.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b2939132)) = box5674_5_gram64_run16 := by decide +kernel

private def box5674_5_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run16.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091))).map Grid.toRows)
private def box5674_5_gram64_run24 : Option (Grid 12) := box5674_5_gram64_run24Rows.map Grid.ofRows
private theorem box5674_5_gram64_run24_eq : (box5674_5_gram64_run16.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091)) = box5674_5_gram64_run24 := by decide +kernel

private def box5674_5_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run24.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b396))).map Grid.toRows)
private def box5674_5_gram64_run32 : Option (Grid 12) := box5674_5_gram64_run32Rows.map Grid.ofRows
private theorem box5674_5_gram64_run32_eq : (box5674_5_gram64_run24.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b396)) = box5674_5_gram64_run32 := by decide +kernel

private def box5674_5_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run32.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194))).map Grid.toRows)
private def box5674_5_gram64_run40 : Option (Grid 12) := box5674_5_gram64_run40Rows.map Grid.ofRows
private theorem box5674_5_gram64_run40_eq : (box5674_5_gram64_run32.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194)) = box5674_5_gram64_run40 := by decide +kernel

private def box5674_5_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run40.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194))).map Grid.toRows)
private def box5674_5_gram64_run48 : Option (Grid 12) := box5674_5_gram64_run48Rows.map Grid.ofRows
private theorem box5674_5_gram64_run48_eq : (box5674_5_gram64_run40.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194)) = box5674_5_gram64_run48 := by decide +kernel

private def box5674_5_gram64_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run48.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162))).map Grid.toRows)
private def box5674_5_gram64_run56 : Option (Grid 12) := box5674_5_gram64_run56Rows.map Grid.ofRows
private theorem box5674_5_gram64_run56_eq : (box5674_5_gram64_run48.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1946492b162)) = box5674_5_gram64_run56 := by decide +kernel

private def box5674_5_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram64_run56.bind (run row5674Orientation.signs 2 0x21b6b194))).map Grid.toRows)
private def box5674_5_gram64_run64 : Option (Grid 12) := box5674_5_gram64_run64Rows.map Grid.ofRows
private theorem box5674_5_gram64_run64_eq : (box5674_5_gram64_run56.bind (run row5674Orientation.signs 2 0x21b6b194)) = box5674_5_gram64_run64 := by decide +kernel

private theorem box5674_5_gram64_run : box5674_5_gram63_left.bind (run row5674Orientation.signs 66 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b29391329031403193212130421032103296439193212130321032969132932121303210) = box5674_5_gram64_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b29391329031403193212130421032103296439193212130321032969132932121303210 box5674_5_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b293913290314031932121304210321032964391 box5674_5_gram64_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b2939132 box5674_5_gram64_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091 box5674_5_gram64_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b396 box5674_5_gram64_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194 box5674_5_gram64_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194 box5674_5_gram64_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b194b94121303210b4963296b1946492b162 box5674_5_gram64_run56_eq (box5674_5_gram64_run64_eq))))))))

def box5674_5_gram64 : Tree 12 := .close 66 0x21b6b194b94121303210b4963296b1946492b162b932b29142919321213032103296b194b9329132b2919321213032103296b194b93291329321b430423021303210b3963296b293b162b062b932913243914091903193214290213032103296b29391329031403193212130421032103296439193212130321032969132932121303210
private theorem box5674_5_gram64_checked : box5674_5_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram64_run (by decide +kernel)

private def box5674_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram63_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b3a2ba3221303210a3973296a29595b3a2b3ba93b293b93221303210))).map Grid.toRows)
private def box5674_5_gram65_run0 : Option (Grid 12) := box5674_5_gram65_run0Rows.map Grid.ofRows
private theorem box5674_5_gram65_run0_eq : (box5674_5_gram63_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b3a2ba3221303210a3973296a29595b3a2b3ba93b293b93221303210)) = box5674_5_gram65_run0 := by decide +kernel

private def box5674_5_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram65_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b3a2ba3221303210a3973296))).map Grid.toRows)
private def box5674_5_gram65_run8 : Option (Grid 12) := box5674_5_gram65_run8Rows.map Grid.ofRows
private theorem box5674_5_gram65_run8_eq : (box5674_5_gram65_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b3a2ba3221303210a3973296)) = box5674_5_gram65_run8 := by decide +kernel

private def box5674_5_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram65_run8.bind (run row5674Orientation.signs 1 0x2196))).map Grid.toRows)
private def box5674_5_gram65_run16 : Option (Grid 12) := box5674_5_gram65_run16Rows.map Grid.ofRows
private theorem box5674_5_gram65_run16_eq : (box5674_5_gram65_run8.bind (run row5674Orientation.signs 1 0x2196)) = box5674_5_gram65_run16 := by decide +kernel

private theorem box5674_5_gram65_run : box5674_5_gram63_right.bind (run row5674Orientation.signs 17 0x219692a5a2b3b3a2ba3221303210a3973296a29595b3a2b3ba93b293b93221303210) = box5674_5_gram65_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x219692a5a2b3b3a2ba3221303210a3973296a29595b3a2b3ba93b293b93221303210 box5674_5_gram65_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x219692a5a2b3b3a2ba3221303210a3973296 box5674_5_gram65_run8_eq (box5674_5_gram65_run16_eq))

def box5674_5_gram65 : Tree 12 := .close 17 0x219692a5a2b3b3a2ba3221303210a3973296a29595b3a2b3ba93b293b93221303210
private theorem box5674_5_gram65_checked : box5674_5_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram65_run (by decide +kernel)

def box5674_5_gram63 : Tree 12 := .split 62 0x53a7a397329691629321213032103296916293212130321032969362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210 3 9 (-98914739961812) box5674_5_gram64 box5674_5_gram65
private theorem box5674_5_gram63_checked : box5674_5_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram63_run box5674_5_gram63_left_eq box5674_5_gram63_right_eq box5674_5_gram64_checked box5674_5_gram65_checked

def box5674_5_gram59 : Tree 12 := .split 29 0x32969321213032103296932121303210329691629321213032103296916293212130321032969321213032103296932121303296932191628194 7 9 (-159249262494504) box5674_5_gram60 box5674_5_gram63
theorem box5674_5_gram59_checked : box5674_5_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram59_run box5674_5_gram59_left_eq box5674_5_gram59_right_eq box5674_5_gram60_checked box5674_5_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
