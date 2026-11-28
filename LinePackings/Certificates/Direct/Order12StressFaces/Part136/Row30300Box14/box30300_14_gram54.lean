module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds

/-! # Gram checks for row 30300 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram53_left.bind (run row30300Orientation.signs 1 0x2194))).map Grid.toRows)
private def box30300_14_gram54_run0 : Option (Grid 12) := box30300_14_gram54_run0Rows.map Grid.ofRows
private theorem box30300_14_gram54_run0_eq : (box30300_14_gram53_left.bind (run row30300Orientation.signs 1 0x2194)) = box30300_14_gram54_run0 := by decide +kernel

private theorem box30300_14_gram54_run : box30300_14_gram53_left.bind (run row30300Orientation.signs 1 0x2194) = box30300_14_gram54_run0 :=
  box30300_14_gram54_run0_eq

private def box30300_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram54_run0 0 0 5 6 (97247831094554) false).map Grid.toRows)
private def box30300_14_gram54_left : Option (Grid 12) := box30300_14_gram54_leftRows.map Grid.ofRows
private theorem box30300_14_gram54_left_eq : splitChild? row30300Orientation.signs box30300_14_gram54_run0 0 0 5 6 (97247831094554) false = box30300_14_gram54_left := by decide +kernel

private def box30300_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram54_run0 0 0 5 6 (97247831094554) true).map Grid.toRows)
private def box30300_14_gram54_right : Option (Grid 12) := box30300_14_gram54_rightRows.map Grid.ofRows
private theorem box30300_14_gram54_right_eq : splitChild? row30300Orientation.signs box30300_14_gram54_run0 0 0 5 6 (97247831094554) true = box30300_14_gram54_right := by decide +kernel

private def box30300_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram54_left.bind (run row30300Orientation.signs 14 0x53a85398a961a3619361312093b8a685426521659864856496546154))).map Grid.toRows)
private def box30300_14_gram55_run0 : Option (Grid 12) := box30300_14_gram55_run0Rows.map Grid.ofRows
private theorem box30300_14_gram55_run0_eq : (box30300_14_gram54_left.bind (run row30300Orientation.signs 14 0x53a85398a961a3619361312093b8a685426521659864856496546154)) = box30300_14_gram55_run0 := by decide +kernel

private theorem box30300_14_gram55_run : box30300_14_gram54_left.bind (run row30300Orientation.signs 14 0x53a85398a961a3619361312093b8a685426521659864856496546154) = box30300_14_gram55_run0 :=
  box30300_14_gram55_run0_eq

private def box30300_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram55_run0 0 0 4 5 (75934622407819) false).map Grid.toRows)
private def box30300_14_gram55_left : Option (Grid 12) := box30300_14_gram55_leftRows.map Grid.ofRows
private theorem box30300_14_gram55_left_eq : splitChild? row30300Orientation.signs box30300_14_gram55_run0 0 0 4 5 (75934622407819) false = box30300_14_gram55_left := by decide +kernel

private def box30300_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram55_run0 0 0 4 5 (75934622407819) true).map Grid.toRows)
private def box30300_14_gram55_right : Option (Grid 12) := box30300_14_gram55_rightRows.map Grid.ofRows
private theorem box30300_14_gram55_right_eq : splitChild? row30300Orientation.signs box30300_14_gram55_run0 0 0 4 5 (75934622407819) true = box30300_14_gram55_right := by decide +kernel

private def box30300_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram55_left.bind (run row30300Orientation.signs 32 0x9832321093b831b8b398b198b3a79385a36592548154215493825362ba61321053a831a6b1968196a195a985a68582654265216598648564a9549654925491546154))).map Grid.toRows)
private def box30300_14_gram56_run0 : Option (Grid 12) := box30300_14_gram56_run0Rows.map Grid.ofRows
private theorem box30300_14_gram56_run0_eq : (box30300_14_gram55_left.bind (run row30300Orientation.signs 32 0x9832321093b831b8b398b198b3a79385a36592548154215493825362ba61321053a831a6b1968196a195a985a68582654265216598648564a9549654925491546154)) = box30300_14_gram56_run0 := by decide +kernel

private def box30300_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram56_run0.bind (run row30300Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30300_14_gram56_run32 : Option (Grid 12) := box30300_14_gram56_run32Rows.map Grid.ofRows
private theorem box30300_14_gram56_run32_eq : (box30300_14_gram56_run0.bind (run row30300Orientation.signs 1 0x9832)) = box30300_14_gram56_run32 := by decide +kernel

private theorem box30300_14_gram56_run : box30300_14_gram55_left.bind (run row30300Orientation.signs 33 0x9832321093b831b8b398b198b3a79385a36592548154215493825362ba61321053a831a6b1968196a195a985a68582654265216598648564a9549654925491546154) = box30300_14_gram56_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0x9832321093b831b8b398b198b3a79385a36592548154215493825362ba61321053a831a6b1968196a195a985a68582654265216598648564a9549654925491546154 box30300_14_gram56_run0_eq (box30300_14_gram56_run32_eq)

def box30300_14_gram56 : Tree 12 := .close 33 0x9832321093b831b8b398b198b3a79385a36592548154215493825362ba61321053a831a6b1968196a195a985a68582654265216598648564a9549654925491546154
private theorem box30300_14_gram56_checked : box30300_14_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram56_run (by decide +kernel)

private def box30300_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram55_right.bind (run row30300Orientation.signs 32 0x82638253536263523210639893b6538663853165938253626352321063a8b3a7a36531655362ba61321053a8b196a195a68582653165216598648564a954a6549654925491546154))).map Grid.toRows)
private def box30300_14_gram57_run0 : Option (Grid 12) := box30300_14_gram57_run0Rows.map Grid.ofRows
private theorem box30300_14_gram57_run0_eq : (box30300_14_gram55_right.bind (run row30300Orientation.signs 32 0x82638253536263523210639893b6538663853165938253626352321063a8b3a7a36531655362ba61321053a8b196a195a68582653165216598648564a954a6549654925491546154)) = box30300_14_gram57_run0 := by decide +kernel

private def box30300_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram57_run0.bind (run row30300Orientation.signs 4 0x8263825353626352))).map Grid.toRows)
private def box30300_14_gram57_run32 : Option (Grid 12) := box30300_14_gram57_run32Rows.map Grid.ofRows
private theorem box30300_14_gram57_run32_eq : (box30300_14_gram57_run0.bind (run row30300Orientation.signs 4 0x8263825353626352)) = box30300_14_gram57_run32 := by decide +kernel

private theorem box30300_14_gram57_run : box30300_14_gram55_right.bind (run row30300Orientation.signs 36 0x82638253536263523210639893b6538663853165938253626352321063a8b3a7a36531655362ba61321053a8b196a195a68582653165216598648564a954a6549654925491546154) = box30300_14_gram57_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x82638253536263523210639893b6538663853165938253626352321063a8b3a7a36531655362ba61321053a8b196a195a68582653165216598648564a954a6549654925491546154 box30300_14_gram57_run0_eq (box30300_14_gram57_run32_eq)

def box30300_14_gram57 : Tree 12 := .close 36 0x82638253536263523210639893b6538663853165938253626352321063a8b3a7a36531655362ba61321053a8b196a195a68582653165216598648564a954a6549654925491546154
private theorem box30300_14_gram57_checked : box30300_14_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram57_run (by decide +kernel)

def box30300_14_gram55 : Tree 12 := .split 14 0x53a85398a961a3619361312093b8a685426521659864856496546154 4 5 (75934622407819) box30300_14_gram56 box30300_14_gram57
private theorem box30300_14_gram55_checked : box30300_14_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram55_run box30300_14_gram55_left_eq box30300_14_gram55_right_eq box30300_14_gram56_checked box30300_14_gram57_checked

private def box30300_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram54_right.bind (run row30300Orientation.signs 16 0xa3619361a942a265a2549254312093b8a6857465426521659864856496546154))).map Grid.toRows)
private def box30300_14_gram58_run0 : Option (Grid 12) := box30300_14_gram58_run0Rows.map Grid.ofRows
private theorem box30300_14_gram58_run0_eq : (box30300_14_gram54_right.bind (run row30300Orientation.signs 16 0xa3619361a942a265a2549254312093b8a6857465426521659864856496546154)) = box30300_14_gram58_run0 := by decide +kernel

private theorem box30300_14_gram58_run : box30300_14_gram54_right.bind (run row30300Orientation.signs 16 0xa3619361a942a265a2549254312093b8a6857465426521659864856496546154) = box30300_14_gram58_run0 :=
  box30300_14_gram58_run0_eq

private def box30300_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram58_run0 0 0 4 5 (75934622407819) false).map Grid.toRows)
private def box30300_14_gram58_left : Option (Grid 12) := box30300_14_gram58_leftRows.map Grid.ofRows
private theorem box30300_14_gram58_left_eq : splitChild? row30300Orientation.signs box30300_14_gram58_run0 0 0 4 5 (75934622407819) false = box30300_14_gram58_left := by decide +kernel

private def box30300_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram58_run0 0 0 4 5 (75934622407819) true).map Grid.toRows)
private def box30300_14_gram58_right : Option (Grid 12) := box30300_14_gram58_rightRows.map Grid.ofRows
private theorem box30300_14_gram58_right_eq : splitChild? row30300Orientation.signs box30300_14_gram58_run0 0 0 4 5 (75934622407819) true = box30300_14_gram58_right := by decide +kernel

private def box30300_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram58_left.bind (run row30300Orientation.signs 32 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a853a8b198a3654365a265316572a492548154536260525021321053a831a6b496b196819674a5a195a985a68582654265216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_14_gram59_run0 : Option (Grid 12) := box30300_14_gram59_run0Rows.map Grid.ofRows
private theorem box30300_14_gram59_run0_eq : (box30300_14_gram58_left.bind (run row30300Orientation.signs 32 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a853a8b198a3654365a265316572a492548154536260525021321053a831a6b496b196819674a5a195a985a68582654265216598648564a954a654965491546154)) = box30300_14_gram59_run0 := by decide +kernel

private def box30300_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram59_run0.bind (run row30300Orientation.signs 32 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a8))).map Grid.toRows)
private def box30300_14_gram59_run32 : Option (Grid 12) := box30300_14_gram59_run32Rows.map Grid.ofRows
private theorem box30300_14_gram59_run32_eq : (box30300_14_gram59_run0.bind (run row30300Orientation.signs 32 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a8)) = box30300_14_gram59_run32 := by decide +kernel

private def box30300_14_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram59_run32.bind (run row30300Orientation.signs 32 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b9))).map Grid.toRows)
private def box30300_14_gram59_run64 : Option (Grid 12) := box30300_14_gram59_run64Rows.map Grid.ofRows
private theorem box30300_14_gram59_run64_eq : (box30300_14_gram59_run32.bind (run row30300Orientation.signs 32 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b9)) = box30300_14_gram59_run64 := by decide +kernel

private def box30300_14_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram59_run64.bind (run row30300Orientation.signs 22 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7))).map Grid.toRows)
private def box30300_14_gram59_run96 : Option (Grid 12) := box30300_14_gram59_run96Rows.map Grid.ofRows
private theorem box30300_14_gram59_run96_eq : (box30300_14_gram59_run64.bind (run row30300Orientation.signs 22 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7)) = box30300_14_gram59_run96 := by decide +kernel

private theorem box30300_14_gram59_run : box30300_14_gram58_left.bind (run row30300Orientation.signs 118 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a853a8b198a3654365a265316572a492548154536260525021321053a831a6b496b196819674a5a195a985a68582654265216598648564a954a654965491546154) = box30300_14_gram59_run96 :=
  run_from_eq row30300Orientation.signs 32 86 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a853a8b198a3654365a265316572a492548154536260525021321053a831a6b496b196819674a5a195a985a68582654265216598648564a954a654965491546154 box30300_14_gram59_run0_eq (run_from_eq row30300Orientation.signs 32 54 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a8 box30300_14_gram59_run32_eq (run_from_eq row30300Orientation.signs 32 22 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b9 box30300_14_gram59_run64_eq (box30300_14_gram59_run96_eq)))

def box30300_14_gram59 : Tree 12 := .close 118 0xa2533210538631953265536263523210639893b7b3a73195a365ba7353629732b36193613120321063a893b7b3a7b385a3653265316572a474a3ba73536263529732b36193613120321074b963a893b7b3a7b385a3653265316572a474a3ba734382536263529732321074b963a8b3a7b385a36543653265316572a474a393824382536263529732743293613160321063a89385a3654365316572a4536260527432ba61b5615061321063a853a8b198a3654365a265316572a492548154536260525021321053a831a6b496b196819674a5a195a985a68582654265216598648564a954a654965491546154
private theorem box30300_14_gram59_checked : box30300_14_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram59_run (by decide +kernel)

private def box30300_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram58_right.bind (run row30300Orientation.signs 25 0x5362321063a8a36531655362321063a8a3653165536232103165536153a83165a36153a85398a68521658564a954a6546154))).map Grid.toRows)
private def box30300_14_gram60_run0 : Option (Grid 12) := box30300_14_gram60_run0Rows.map Grid.ofRows
private theorem box30300_14_gram60_run0_eq : (box30300_14_gram58_right.bind (run row30300Orientation.signs 25 0x5362321063a8a36531655362321063a8a3653165536232103165536153a83165a36153a85398a68521658564a954a6546154)) = box30300_14_gram60_run0 := by decide +kernel

private theorem box30300_14_gram60_run : box30300_14_gram58_right.bind (run row30300Orientation.signs 25 0x5362321063a8a36531655362321063a8a3653165536232103165536153a83165a36153a85398a68521658564a954a6546154) = box30300_14_gram60_run0 :=
  box30300_14_gram60_run0_eq

private def box30300_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram60_run0 0 0 5 6 (102138507439971) false).map Grid.toRows)
private def box30300_14_gram60_left : Option (Grid 12) := box30300_14_gram60_leftRows.map Grid.ofRows
private theorem box30300_14_gram60_left_eq : splitChild? row30300Orientation.signs box30300_14_gram60_run0 0 0 5 6 (102138507439971) false = box30300_14_gram60_left := by decide +kernel

private def box30300_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram60_run0 0 0 5 6 (102138507439971) true).map Grid.toRows)
private def box30300_14_gram60_right : Option (Grid 12) := box30300_14_gram60_rightRows.map Grid.ofRows
private theorem box30300_14_gram60_right_eq : splitChild? row30300Orientation.signs box30300_14_gram60_run0 0 0 5 6 (102138507439971) true = box30300_14_gram60_right := by decide +kernel

private def box30300_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram60_left.bind (run row30300Orientation.signs 19 0xa65353626352a3613120321063a853a832a8a195a985a685a285a36582653165216585646154))).map Grid.toRows)
private def box30300_14_gram61_run0 : Option (Grid 12) := box30300_14_gram61_run0Rows.map Grid.ofRows
private theorem box30300_14_gram61_run0_eq : (box30300_14_gram60_left.bind (run row30300Orientation.signs 19 0xa65353626352a3613120321063a853a832a8a195a985a685a285a36582653165216585646154)) = box30300_14_gram61_run0 := by decide +kernel

private theorem box30300_14_gram61_run : box30300_14_gram60_left.bind (run row30300Orientation.signs 19 0xa65353626352a3613120321063a853a832a8a195a985a685a285a36582653165216585646154) = box30300_14_gram61_run0 :=
  box30300_14_gram61_run0_eq

def box30300_14_gram61 : Tree 12 := .close 19 0xa65353626352a3613120321063a853a832a8a195a985a685a285a36582653165216585646154
private theorem box30300_14_gram61_checked : box30300_14_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram61_run (by decide +kernel)

private def box30300_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram60_right.bind (run row30300Orientation.signs 15 0x63a5a685856353626352321063a853a8a685a365316521658564a6546154))).map Grid.toRows)
private def box30300_14_gram62_run0 : Option (Grid 12) := box30300_14_gram62_run0Rows.map Grid.ofRows
private theorem box30300_14_gram62_run0_eq : (box30300_14_gram60_right.bind (run row30300Orientation.signs 15 0x63a5a685856353626352321063a853a8a685a365316521658564a6546154)) = box30300_14_gram62_run0 := by decide +kernel

private theorem box30300_14_gram62_run : box30300_14_gram60_right.bind (run row30300Orientation.signs 15 0x63a5a685856353626352321063a853a8a685a365316521658564a6546154) = box30300_14_gram62_run0 :=
  box30300_14_gram62_run0_eq

def box30300_14_gram62 : Tree 12 := .close 15 0x63a5a685856353626352321063a853a8a685a365316521658564a6546154
private theorem box30300_14_gram62_checked : box30300_14_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram62_run (by decide +kernel)

def box30300_14_gram60 : Tree 12 := .split 25 0x5362321063a8a36531655362321063a8a3653165536232103165536153a83165a36153a85398a68521658564a954a6546154 5 6 (102138507439971) box30300_14_gram61 box30300_14_gram62
private theorem box30300_14_gram60_checked : box30300_14_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram60_run box30300_14_gram60_left_eq box30300_14_gram60_right_eq box30300_14_gram61_checked box30300_14_gram62_checked

def box30300_14_gram58 : Tree 12 := .split 16 0xa3619361a942a265a2549254312093b8a6857465426521659864856496546154 4 5 (75934622407819) box30300_14_gram59 box30300_14_gram60
private theorem box30300_14_gram58_checked : box30300_14_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram58_run box30300_14_gram58_left_eq box30300_14_gram58_right_eq box30300_14_gram59_checked box30300_14_gram60_checked

def box30300_14_gram54 : Tree 12 := .split 1 0x2194 5 6 (97247831094554) box30300_14_gram55 box30300_14_gram58
theorem box30300_14_gram54_checked : box30300_14_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram54_run box30300_14_gram54_left_eq box30300_14_gram54_right_eq box30300_14_gram55_checked box30300_14_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
