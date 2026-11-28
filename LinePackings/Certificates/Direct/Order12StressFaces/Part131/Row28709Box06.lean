module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box28709_6_start : Option (Grid 12) := box28709_6_startRows.map Grid.ofRows
private theorem box28709_6_start_eq : (some (angleStart row28709Pattern row28709Cuts (208959985835573, 209329421742506))) = box28709_6_start := by decide +kernel

private def box28709_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_start.bind (run row28709Orientation.signs 17 0x75b454b343a994a08297409194a097b8b3986497b784b0938491409194a0b9a8b9a3))).map Grid.toRows)
private def box28709_6_gram0_run0 : Option (Grid 12) := box28709_6_gram0_run0Rows.map Grid.ofRows
private theorem box28709_6_gram0_run0_eq : (box28709_6_start.bind (run row28709Orientation.signs 17 0x75b454b343a994a08297409194a097b8b3986497b784b0938491409194a0b9a8b9a3)) = box28709_6_gram0_run0 := by decide +kernel

private theorem box28709_6_gram0_run : box28709_6_start.bind (run row28709Orientation.signs 17 0x75b454b343a994a08297409194a097b8b3986497b784b0938491409194a0b9a8b9a3) = box28709_6_gram0_run0 :=
  box28709_6_gram0_run0_eq

private def box28709_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_6_gram0_run0 0 0 1 10 (170310441457580) false).map Grid.toRows)
private def box28709_6_gram0_left : Option (Grid 12) := box28709_6_gram0_leftRows.map Grid.ofRows
private theorem box28709_6_gram0_left_eq : splitChild? row28709Orientation.signs box28709_6_gram0_run0 0 0 1 10 (170310441457580) false = box28709_6_gram0_left := by decide +kernel

private def box28709_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_6_gram0_run0 0 0 1 10 (170310441457580) true).map Grid.toRows)
private def box28709_6_gram0_right : Option (Grid 12) := box28709_6_gram0_rightRows.map Grid.ofRows
private theorem box28709_6_gram0_right_eq : splitChild? row28709Orientation.signs box28709_6_gram0_run0 0 0 1 10 (170310441457580) true = box28709_6_gram0_right := by decide +kernel

private def box28709_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram0_left.bind (run row28709Orientation.signs 32 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091a0318031403132b03270ba4043a997b8b9a8b0a8b28771b4ba84b78494a384a391a381a3a143b043849173914391709140918271a0318031b0a8b19891a381a3))).map Grid.toRows)
private def box28709_6_gram1_run0 : Option (Grid 12) := box28709_6_gram1_run0Rows.map Grid.ofRows
private theorem box28709_6_gram1_run0_eq : (box28709_6_gram0_left.bind (run row28709Orientation.signs 32 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091a0318031403132b03270ba4043a997b8b9a8b0a8b28771b4ba84b78494a384a391a381a3a143b043849173914391709140918271a0318031b0a8b19891a381a3)) = box28709_6_gram1_run0 := by decide +kernel

private def box28709_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram1_run0.bind (run row28709Orientation.signs 32 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091))).map Grid.toRows)
private def box28709_6_gram1_run32 : Option (Grid 12) := box28709_6_gram1_run32Rows.map Grid.ofRows
private theorem box28709_6_gram1_run32_eq : (box28709_6_gram1_run0.bind (run row28709Orientation.signs 32 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091)) = box28709_6_gram1_run32 := by decide +kernel

private def box28709_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram1_run32.bind (run row28709Orientation.signs 23 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a3))).map Grid.toRows)
private def box28709_6_gram1_run64 : Option (Grid 12) := box28709_6_gram1_run64Rows.map Grid.ofRows
private theorem box28709_6_gram1_run64_eq : (box28709_6_gram1_run32.bind (run row28709Orientation.signs 23 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a3)) = box28709_6_gram1_run64 := by decide +kernel

private theorem box28709_6_gram1_run : box28709_6_gram0_left.bind (run row28709Orientation.signs 87 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091a0318031403132b03270ba4043a997b8b9a8b0a8b28771b4ba84b78494a384a391a381a3a143b043849173914391709140918271a0318031b0a8b19891a381a3) = box28709_6_gram1_run64 :=
  run_from_eq row28709Orientation.signs 32 55 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091a0318031403132b03270ba4043a997b8b9a8b0a8b28771b4ba84b78494a384a391a381a3a143b043849173914391709140918271a0318031b0a8b19891a381a3 box28709_6_gram1_run0_eq (run_from_eq row28709Orientation.signs 32 23 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091 box28709_6_gram1_run32_eq (box28709_6_gram1_run64_eq))

def box28709_6_gram1 : Tree 12 := .close 87 0x719661b5719494a391a3b673a1437632738132b063a943a997b8b9a8b0a8b398b198a697a79473947194a6b394a391a381a3b273b653a143b043763273914391a031803132b0ba40762043a997b8b9a8b0a8b39873947194609494a391a381a3b273a143b0436491739143917091a0318031403132b03270ba4043a997b8b9a8b0a8b28771b4ba84b78494a384a391a381a3a143b043849173914391709140918271a0318031b0a8b19891a381a3
private theorem box28709_6_gram1_checked : box28709_6_gram1.checkToFrom row28709Orientation.signs (fun _ => false) box28709_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box28709_6_gram1_run (by decide +kernel)

private def box28709_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram0_right.bind (run row28709Orientation.signs 32 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b19854b3b043b051b9a8b398b19850435431ba4043a9b9a8b0a8b78454b3b04394a0ba4043a9b0438491409194a043a9b0a8908343914091803194a091a381a3a031))).map Grid.toRows)
private def box28709_6_gram2_run0 : Option (Grid 12) := box28709_6_gram2_run0Rows.map Grid.ofRows
private theorem box28709_6_gram2_run0_eq : (box28709_6_gram0_right.bind (run row28709Orientation.signs 32 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b19854b3b043b051b9a8b398b19850435431ba4043a9b9a8b0a8b78454b3b04394a0ba4043a9b0438491409194a043a9b0a8908343914091803194a091a381a3a031)) = box28709_6_gram2_run0 := by decide +kernel

private def box28709_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram2_run0.bind (run row28709Orientation.signs 20 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b198))).map Grid.toRows)
private def box28709_6_gram2_run32 : Option (Grid 12) := box28709_6_gram2_run32Rows.map Grid.ofRows
private theorem box28709_6_gram2_run32_eq : (box28709_6_gram2_run0.bind (run row28709Orientation.signs 20 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b198)) = box28709_6_gram2_run32 := by decide +kernel

private theorem box28709_6_gram2_run : box28709_6_gram0_right.bind (run row28709Orientation.signs 52 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b19854b3b043b051b9a8b398b19850435431ba4043a9b9a8b0a8b78454b3b04394a0ba4043a9b0438491409194a043a9b0a8908343914091803194a091a381a3a031) = box28709_6_gram2_run32 :=
  run_from_eq row28709Orientation.signs 32 20 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b19854b3b043b051b9a8b398b19850435431ba4043a9b9a8b0a8b78454b3b04394a0ba4043a9b0438491409194a043a9b0a8908343914091803194a091a381a3a031 box28709_6_gram2_run0_eq (box28709_6_gram2_run32_eq)

private def box28709_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_6_gram2_run32 0 0 1 10 (189819931600043) false).map Grid.toRows)
private def box28709_6_gram2_left : Option (Grid 12) := box28709_6_gram2_leftRows.map Grid.ofRows
private theorem box28709_6_gram2_left_eq : splitChild? row28709Orientation.signs box28709_6_gram2_run32 0 0 1 10 (189819931600043) false = box28709_6_gram2_left := by decide +kernel

private def box28709_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_6_gram2_run32 0 0 1 10 (189819931600043) true).map Grid.toRows)
private def box28709_6_gram2_right : Option (Grid 12) := box28709_6_gram2_rightRows.map Grid.ofRows
private theorem box28709_6_gram2_right_eq : splitChild? row28709Orientation.signs box28709_6_gram2_run32 0 0 1 10 (189819931600043) true = box28709_6_gram2_right := by decide +kernel

private def box28709_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram2_left.bind (run row28709Orientation.signs 32 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b19861b571947094609464b39083b04354b164914391709140919031803194a0ba4097b8b9a8b7a8b0a8b19861b5719491a381a380a3b653b04343a1a781a031ba40))).map Grid.toRows)
private def box28709_6_gram3_run0 : Option (Grid 12) := box28709_6_gram3_run0Rows.map Grid.ofRows
private theorem box28709_6_gram3_run0_eq : (box28709_6_gram2_left.bind (run row28709Orientation.signs 32 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b19861b571947094609464b39083b04354b164914391709140919031803194a0ba4097b8b9a8b7a8b0a8b19861b5719491a381a380a3b653b04343a1a781a031ba40)) = box28709_6_gram3_run0 := by decide +kernel

private def box28709_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram3_run0.bind (run row28709Orientation.signs 32 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b198))).map Grid.toRows)
private def box28709_6_gram3_run32 : Option (Grid 12) := box28709_6_gram3_run32Rows.map Grid.ofRows
private theorem box28709_6_gram3_run32_eq : (box28709_6_gram3_run0.bind (run row28709Orientation.signs 32 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b198)) = box28709_6_gram3_run32 := by decide +kernel

private def box28709_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram3_run32.bind (run row28709Orientation.signs 29 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40))).map Grid.toRows)
private def box28709_6_gram3_run64 : Option (Grid 12) := box28709_6_gram3_run64Rows.map Grid.ofRows
private theorem box28709_6_gram3_run64_eq : (box28709_6_gram3_run32.bind (run row28709Orientation.signs 29 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40)) = box28709_6_gram3_run64 := by decide +kernel

private theorem box28709_6_gram3_run : box28709_6_gram2_left.bind (run row28709Orientation.signs 93 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b19861b571947094609464b39083b04354b164914391709140919031803194a0ba4097b8b9a8b7a8b0a8b19861b5719491a381a380a3b653b04343a1a781a031ba40) = box28709_6_gram3_run64 :=
  run_from_eq row28709Orientation.signs 32 61 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b19861b571947094609464b39083b04354b164914391709140919031803194a0ba4097b8b9a8b7a8b0a8b19861b5719491a381a380a3b653b04343a1a781a031ba40 box28709_6_gram3_run0_eq (run_from_eq row28709Orientation.signs 32 29 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b198 box28709_6_gram3_run32_eq (box28709_6_gram3_run64_eq))

def box28709_6_gram3 : Tree 12 := .close 93 0x9074906464b3b653607270627691b64063a943a997b8b9a8b398a697649761b5a794719470946094a6b364b3b653b04360727691534194a0ba40762063a943a997b8b9a8b398b198a697649761b5a794719470946094a6b364b3b653b04354b1649170914091534194a0ba40762043a997b8b9a8b0a8b398b19861b571947094609464b39083b04354b164914391709140919031803194a0ba4097b8b9a8b7a8b0a8b19861b5719491a381a380a3b653b04343a1a781a031ba40
private theorem box28709_6_gram3_checked : box28709_6_gram3.checkToFrom row28709Orientation.signs (fun _ => false) box28709_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box28709_6_gram3_run (by decide +kernel)

private def box28709_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram2_right.bind (run row28709Orientation.signs 32 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8b0a876947594719461947094609464b39083b6536491439170914091a7819781a541954153415431903194a0ba40719454b391a381a390a380a3b04343a1a031))).map Grid.toRows)
private def box28709_6_gram4_run0 : Option (Grid 12) := box28709_6_gram4_run0Rows.map Grid.ofRows
private theorem box28709_6_gram4_run0_eq : (box28709_6_gram2_right.bind (run row28709Orientation.signs 32 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8b0a876947594719461947094609464b39083b6536491439170914091a7819781a541954153415431903194a0ba40719454b391a381a390a380a3b04343a1a031)) = box28709_6_gram4_run0 := by decide +kernel

private def box28709_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_6_gram4_run0.bind (run row28709Orientation.signs 20 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8))).map Grid.toRows)
private def box28709_6_gram4_run32 : Option (Grid 12) := box28709_6_gram4_run32Rows.map Grid.ofRows
private theorem box28709_6_gram4_run32_eq : (box28709_6_gram4_run0.bind (run row28709Orientation.signs 20 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8)) = box28709_6_gram4_run32 := by decide +kernel

private theorem box28709_6_gram4_run : box28709_6_gram2_right.bind (run row28709Orientation.signs 52 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8b0a876947594719461947094609464b39083b6536491439170914091a7819781a541954153415431903194a0ba40719454b391a381a390a380a3b04343a1a031) = box28709_6_gram4_run32 :=
  run_from_eq row28709Orientation.signs 32 20 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8b0a876947594719461947094609464b39083b6536491439170914091a7819781a541954153415431903194a0ba40719454b391a381a390a380a3b04343a1a031 box28709_6_gram4_run0_eq (box28709_6_gram4_run32_eq)

def box28709_6_gram4 : Tree 12 := .close 52 0x916060a9a69761976175a7947194a6b37563b6536072706297817581534194a0ba40762085ba73a8b0a876947594719461947094609464b39083b6536491439170914091a7819781a541954153415431903194a0ba40719454b391a381a390a380a3b04343a1a031
private theorem box28709_6_gram4_checked : box28709_6_gram4.checkToFrom row28709Orientation.signs (fun _ => false) box28709_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box28709_6_gram4_run (by decide +kernel)

def box28709_6_gram2 : Tree 12 := .split 52 0x97b8b398b043b051b9a8b398b198ba40b9a8b051ba40b1987194b051b9a8b0435043ba40b398b19854b3b043b051b9a8b398b19850435431ba4043a9b9a8b0a8b78454b3b04394a0ba4043a9b0438491409194a043a9b0a8908343914091803194a091a381a3a031 1 10 (189819931600043) box28709_6_gram3 box28709_6_gram4
private theorem box28709_6_gram2_checked : box28709_6_gram2.checkToFrom row28709Orientation.signs (fun _ => false) box28709_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box28709_6_gram2_run box28709_6_gram2_left_eq box28709_6_gram2_right_eq box28709_6_gram3_checked box28709_6_gram4_checked

def box28709_6_gram0 : Tree 12 := .split 17 0x75b454b343a994a08297409194a097b8b3986497b784b0938491409194a0b9a8b9a3 1 10 (170310441457580) box28709_6_gram1 box28709_6_gram2
private theorem box28709_6_gram0_checked : box28709_6_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_6_start = true :=
  Tree.checkToFrom_split_eq box28709_6_gram0_run box28709_6_gram0_left_eq box28709_6_gram0_right_eq box28709_6_gram1_checked box28709_6_gram2_checked

def box28709_6 : CoherenceTree 12 := .box box28709_6_gram0

theorem box28709_6_checked : box28709_6.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28709_6_gram0)
    box28709_6_start_eq box28709_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
