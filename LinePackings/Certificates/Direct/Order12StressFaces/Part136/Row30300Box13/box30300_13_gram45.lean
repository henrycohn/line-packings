module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds

/-! # Gram checks for row 30300 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram31_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
private def box30300_13_gram45_run0 : Option (Grid 12) := box30300_13_gram45_run0Rows.map Grid.ofRows
private theorem box30300_13_gram45_run0_eq : (box30300_13_gram31_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_13_gram45_run0 := by decide +kernel

private theorem box30300_13_gram45_run : box30300_13_gram31_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_13_gram45_run0 :=
  box30300_13_gram45_run0_eq

private def box30300_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram45_run0 0 0 4 5 (81014471149383) false).map Grid.toRows)
private def box30300_13_gram45_left : Option (Grid 12) := box30300_13_gram45_leftRows.map Grid.ofRows
private theorem box30300_13_gram45_left_eq : splitChild? row30300Orientation.signs box30300_13_gram45_run0 0 0 4 5 (81014471149383) false = box30300_13_gram45_left := by decide +kernel

private def box30300_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram45_run0 0 0 4 5 (81014471149383) true).map Grid.toRows)
private def box30300_13_gram45_right : Option (Grid 12) := box30300_13_gram45_rightRows.map Grid.ofRows
private theorem box30300_13_gram45_right_eq : splitChild? row30300Orientation.signs box30300_13_gram45_run0 0 0 4 5 (81014471149383) true = box30300_13_gram45_right := by decide +kernel

private def box30300_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram45_left.bind (run row30300Orientation.signs 1 0x2194))).map Grid.toRows)
private def box30300_13_gram46_run0 : Option (Grid 12) := box30300_13_gram46_run0Rows.map Grid.ofRows
private theorem box30300_13_gram46_run0_eq : (box30300_13_gram45_left.bind (run row30300Orientation.signs 1 0x2194)) = box30300_13_gram46_run0 := by decide +kernel

private theorem box30300_13_gram46_run : box30300_13_gram45_left.bind (run row30300Orientation.signs 1 0x2194) = box30300_13_gram46_run0 :=
  box30300_13_gram46_run0_eq

private def box30300_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram46_run0 0 0 5 6 (96993156943041) false).map Grid.toRows)
private def box30300_13_gram46_left : Option (Grid 12) := box30300_13_gram46_leftRows.map Grid.ofRows
private theorem box30300_13_gram46_left_eq : splitChild? row30300Orientation.signs box30300_13_gram46_run0 0 0 5 6 (96993156943041) false = box30300_13_gram46_left := by decide +kernel

private def box30300_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram46_run0 0 0 5 6 (96993156943041) true).map Grid.toRows)
private def box30300_13_gram46_right : Option (Grid 12) := box30300_13_gram46_rightRows.map Grid.ofRows
private theorem box30300_13_gram46_right_eq : splitChild? row30300Orientation.signs box30300_13_gram46_run0 0 0 5 6 (96993156943041) true = box30300_13_gram46_right := by decide +kernel

private def box30300_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram46_left.bind (run row30300Orientation.signs 14 0x536153a85398a961a3619361312093b8a68521659864856496546154))).map Grid.toRows)
private def box30300_13_gram47_run0 : Option (Grid 12) := box30300_13_gram47_run0Rows.map Grid.ofRows
private theorem box30300_13_gram47_run0_eq : (box30300_13_gram46_left.bind (run row30300Orientation.signs 14 0x536153a85398a961a3619361312093b8a68521659864856496546154)) = box30300_13_gram47_run0 := by decide +kernel

private theorem box30300_13_gram47_run : box30300_13_gram46_left.bind (run row30300Orientation.signs 14 0x536153a85398a961a3619361312093b8a68521659864856496546154) = box30300_13_gram47_run0 :=
  box30300_13_gram47_run0_eq

private def box30300_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram47_run0 0 0 4 5 (75681253244677) false).map Grid.toRows)
private def box30300_13_gram47_left : Option (Grid 12) := box30300_13_gram47_leftRows.map Grid.ofRows
private theorem box30300_13_gram47_left_eq : splitChild? row30300Orientation.signs box30300_13_gram47_run0 0 0 4 5 (75681253244677) false = box30300_13_gram47_left := by decide +kernel

private def box30300_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram47_run0 0 0 4 5 (75681253244677) true).map Grid.toRows)
private def box30300_13_gram47_right : Option (Grid 12) := box30300_13_gram47_rightRows.map Grid.ofRows
private theorem box30300_13_gram47_right_eq : splitChild? row30300Orientation.signs box30300_13_gram47_run0 0 0 4 5 (75681253244677) true = box30300_13_gram47_right := by decide +kernel

private def box30300_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram47_left.bind (run row30300Orientation.signs 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154))).map Grid.toRows)
private def box30300_13_gram48_run0 : Option (Grid 12) := box30300_13_gram48_run0Rows.map Grid.ofRows
private theorem box30300_13_gram48_run0_eq : (box30300_13_gram47_left.bind (run row30300Orientation.signs 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154)) = box30300_13_gram48_run0 := by decide +kernel

private theorem box30300_13_gram48_run : box30300_13_gram47_left.bind (run row30300Orientation.signs 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154) = box30300_13_gram48_run0 :=
  box30300_13_gram48_run0_eq

def box30300_13_gram48 : Tree 12 := .close 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154
private theorem box30300_13_gram48_checked : box30300_13_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram48_run (by decide +kernel)

private def box30300_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram47_right.bind (run row30300Orientation.signs 32 0x8643438263524352321031b8b3a753866385a36543658154825353626352ba61321053a8b1968196a195a985a685826542653165216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_13_gram49_run0 : Option (Grid 12) := box30300_13_gram49_run0Rows.map Grid.ofRows
private theorem box30300_13_gram49_run0_eq : (box30300_13_gram47_right.bind (run row30300Orientation.signs 32 0x8643438263524352321031b8b3a753866385a36543658154825353626352ba61321053a8b1968196a195a985a685826542653165216598648564a954a654965491546154)) = box30300_13_gram49_run0 := by decide +kernel

private def box30300_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram49_run0.bind (run row30300Orientation.signs 2 0x86434382))).map Grid.toRows)
private def box30300_13_gram49_run32 : Option (Grid 12) := box30300_13_gram49_run32Rows.map Grid.ofRows
private theorem box30300_13_gram49_run32_eq : (box30300_13_gram49_run0.bind (run row30300Orientation.signs 2 0x86434382)) = box30300_13_gram49_run32 := by decide +kernel

private theorem box30300_13_gram49_run : box30300_13_gram47_right.bind (run row30300Orientation.signs 34 0x8643438263524352321031b8b3a753866385a36543658154825353626352ba61321053a8b1968196a195a985a685826542653165216598648564a954a654965491546154) = box30300_13_gram49_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x8643438263524352321031b8b3a753866385a36543658154825353626352ba61321053a8b1968196a195a985a685826542653165216598648564a954a654965491546154 box30300_13_gram49_run0_eq (box30300_13_gram49_run32_eq)

def box30300_13_gram49 : Tree 12 := .close 34 0x8643438263524352321031b8b3a753866385a36543658154825353626352ba61321053a8b1968196a195a985a685826542653165216598648564a954a654965491546154
private theorem box30300_13_gram49_checked : box30300_13_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram49_run (by decide +kernel)

def box30300_13_gram47 : Tree 12 := .split 14 0x536153a85398a961a3619361312093b8a68521659864856496546154 4 5 (75681253244677) box30300_13_gram48 box30300_13_gram49
private theorem box30300_13_gram47_checked : box30300_13_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram47_run box30300_13_gram47_left_eq box30300_13_gram47_right_eq box30300_13_gram48_checked box30300_13_gram49_checked

private def box30300_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram46_right.bind (run row30300Orientation.signs 15 0x5361316553a85398b561a3619361312093b8a68521659864856496546154))).map Grid.toRows)
private def box30300_13_gram50_run0 : Option (Grid 12) := box30300_13_gram50_run0Rows.map Grid.ofRows
private theorem box30300_13_gram50_run0_eq : (box30300_13_gram46_right.bind (run row30300Orientation.signs 15 0x5361316553a85398b561a3619361312093b8a68521659864856496546154)) = box30300_13_gram50_run0 := by decide +kernel

private theorem box30300_13_gram50_run : box30300_13_gram46_right.bind (run row30300Orientation.signs 15 0x5361316553a85398b561a3619361312093b8a68521659864856496546154) = box30300_13_gram50_run0 :=
  box30300_13_gram50_run0_eq

private def box30300_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram50_run0 0 0 4 5 (75681253244677) false).map Grid.toRows)
private def box30300_13_gram50_left : Option (Grid 12) := box30300_13_gram50_leftRows.map Grid.ofRows
private theorem box30300_13_gram50_left_eq : splitChild? row30300Orientation.signs box30300_13_gram50_run0 0 0 4 5 (75681253244677) false = box30300_13_gram50_left := by decide +kernel

private def box30300_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram50_run0 0 0 4 5 (75681253244677) true).map Grid.toRows)
private def box30300_13_gram50_right : Option (Grid 12) := box30300_13_gram50_rightRows.map Grid.ofRows
private theorem box30300_13_gram50_right_eq : splitChild? row30300Orientation.signs box30300_13_gram50_run0 0 0 4 5 (75681253244677) true = box30300_13_gram50_right := by decide +kernel

private def box30300_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram50_left.bind (run row30300Orientation.signs 11 0x65835362635232103165536153a8a365216585646154))).map Grid.toRows)
private def box30300_13_gram51_run0 : Option (Grid 12) := box30300_13_gram51_run0Rows.map Grid.ofRows
private theorem box30300_13_gram51_run0_eq : (box30300_13_gram50_left.bind (run row30300Orientation.signs 11 0x65835362635232103165536153a8a365216585646154)) = box30300_13_gram51_run0 := by decide +kernel

private theorem box30300_13_gram51_run : box30300_13_gram50_left.bind (run row30300Orientation.signs 11 0x65835362635232103165536153a8a365216585646154) = box30300_13_gram51_run0 :=
  box30300_13_gram51_run0_eq

def box30300_13_gram51 : Tree 12 := .close 11 0x65835362635232103165536153a8a365216585646154
private theorem box30300_13_gram51_checked : box30300_13_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram51_run (by decide +kernel)

private def box30300_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram50_right.bind (run row30300Orientation.signs 32 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385a3654365326531655362321063a8b3a7a36531655362ba61321093853165b194925453a8b598a685b4657465a36582654265216598648564a6549654a2546154))).map Grid.toRows)
private def box30300_13_gram52_run0 : Option (Grid 12) := box30300_13_gram52_run0Rows.map Grid.ofRows
private theorem box30300_13_gram52_run0_eq : (box30300_13_gram50_right.bind (run row30300Orientation.signs 32 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385a3654365326531655362321063a8b3a7a36531655362ba61321093853165b194925453a8b598a685b4657465a36582654265216598648564a6549654a2546154)) = box30300_13_gram52_run0 := by decide +kernel

private def box30300_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram52_run0.bind (run row30300Orientation.signs 32 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385))).map Grid.toRows)
private def box30300_13_gram52_run32 : Option (Grid 12) := box30300_13_gram52_run32Rows.map Grid.ofRows
private theorem box30300_13_gram52_run32_eq : (box30300_13_gram52_run0.bind (run row30300Orientation.signs 32 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385)) = box30300_13_gram52_run32 := by decide +kernel

private def box30300_13_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram52_run32.bind (run row30300Orientation.signs 27 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a4))).map Grid.toRows)
private def box30300_13_gram52_run64 : Option (Grid 12) := box30300_13_gram52_run64Rows.map Grid.ofRows
private theorem box30300_13_gram52_run64_eq : (box30300_13_gram52_run32.bind (run row30300Orientation.signs 27 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a4)) = box30300_13_gram52_run64 := by decide +kernel

private theorem box30300_13_gram52_run : box30300_13_gram50_right.bind (run row30300Orientation.signs 91 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385a3654365326531655362321063a8b3a7a36531655362ba61321093853165b194925453a8b598a685b4657465a36582654265216598648564a6549654a2546154) = box30300_13_gram52_run64 :=
  run_from_eq row30300Orientation.signs 32 59 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385a3654365326531655362321063a8b3a7a36531655362ba61321093853165b194925453a8b598a685b4657465a36582654265216598648564a6549654a2546154 box30300_13_gram52_run0_eq (run_from_eq row30300Orientation.signs 32 27 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385 box30300_13_gram52_run32_eq (box30300_13_gram52_run64_eq))

def box30300_13_gram52 : Tree 12 := .close 91 0xa2535362321063a83195a2653265a653536263523210639893b7b3a73195b385a365978393825362321087b993b73195973293b772a49732743274b9729893b7b3a7326572a487a374a3ba73973274b993b7b3a7b385a3655362973263a8729897b575a472a487a374a3ba7393824382321074a5b385a3654365326531655362321063a8b3a7a36531655362ba61321093853165b194925453a8b598a685b4657465a36582654265216598648564a6549654a2546154
private theorem box30300_13_gram52_checked : box30300_13_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram52_run (by decide +kernel)

def box30300_13_gram50 : Tree 12 := .split 15 0x5361316553a85398b561a3619361312093b8a68521659864856496546154 4 5 (75681253244677) box30300_13_gram51 box30300_13_gram52
private theorem box30300_13_gram50_checked : box30300_13_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram50_run box30300_13_gram50_left_eq box30300_13_gram50_right_eq box30300_13_gram51_checked box30300_13_gram52_checked

def box30300_13_gram46 : Tree 12 := .split 1 0x2194 5 6 (96993156943041) box30300_13_gram47 box30300_13_gram50
private theorem box30300_13_gram46_checked : box30300_13_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram46_run box30300_13_gram46_left_eq box30300_13_gram46_right_eq box30300_13_gram47_checked box30300_13_gram50_checked

private def box30300_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram45_right.bind (run row30300Orientation.signs 6 0xb594b194b4652194a6549154))).map Grid.toRows)
private def box30300_13_gram53_run0 : Option (Grid 12) := box30300_13_gram53_run0Rows.map Grid.ofRows
private theorem box30300_13_gram53_run0_eq : (box30300_13_gram45_right.bind (run row30300Orientation.signs 6 0xb594b194b4652194a6549154)) = box30300_13_gram53_run0 := by decide +kernel

private theorem box30300_13_gram53_run : box30300_13_gram45_right.bind (run row30300Orientation.signs 6 0xb594b194b4652194a6549154) = box30300_13_gram53_run0 :=
  box30300_13_gram53_run0_eq

private def box30300_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram53_run0 0 0 5 6 (96993156943041) false).map Grid.toRows)
private def box30300_13_gram53_left : Option (Grid 12) := box30300_13_gram53_leftRows.map Grid.ofRows
private theorem box30300_13_gram53_left_eq : splitChild? row30300Orientation.signs box30300_13_gram53_run0 0 0 5 6 (96993156943041) false = box30300_13_gram53_left := by decide +kernel

private def box30300_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram53_run0 0 0 5 6 (96993156943041) true).map Grid.toRows)
private def box30300_13_gram53_right : Option (Grid 12) := box30300_13_gram53_rightRows.map Grid.ofRows
private theorem box30300_13_gram53_right_eq : splitChild? row30300Orientation.signs box30300_13_gram53_run0 0 0 5 6 (96993156943041) true = box30300_13_gram53_right := by decide +kernel

private def box30300_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram53_left.bind (run row30300Orientation.signs 25 0xba61a3615361a1953165a954a94253a85398a265a2549254a3619361312093b8a68574654265b16521659864856496546154))).map Grid.toRows)
private def box30300_13_gram54_run0 : Option (Grid 12) := box30300_13_gram54_run0Rows.map Grid.ofRows
private theorem box30300_13_gram54_run0_eq : (box30300_13_gram53_left.bind (run row30300Orientation.signs 25 0xba61a3615361a1953165a954a94253a85398a265a2549254a3619361312093b8a68574654265b16521659864856496546154)) = box30300_13_gram54_run0 := by decide +kernel

private theorem box30300_13_gram54_run : box30300_13_gram53_left.bind (run row30300Orientation.signs 25 0xba61a3615361a1953165a954a94253a85398a265a2549254a3619361312093b8a68574654265b16521659864856496546154) = box30300_13_gram54_run0 :=
  box30300_13_gram54_run0_eq

private def box30300_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram54_run0 0 0 4 5 (86347689054088) false).map Grid.toRows)
private def box30300_13_gram54_left : Option (Grid 12) := box30300_13_gram54_leftRows.map Grid.ofRows
private theorem box30300_13_gram54_left_eq : splitChild? row30300Orientation.signs box30300_13_gram54_run0 0 0 4 5 (86347689054088) false = box30300_13_gram54_left := by decide +kernel

private def box30300_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram54_run0 0 0 4 5 (86347689054088) true).map Grid.toRows)
private def box30300_13_gram54_right : Option (Grid 12) := box30300_13_gram54_rightRows.map Grid.ofRows
private theorem box30300_13_gram54_right_eq : splitChild? row30300Orientation.signs box30300_13_gram54_run0 0 0 4 5 (86347689054088) true = box30300_13_gram54_right := by decide +kernel

private def box30300_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram54_left.bind (run row30300Orientation.signs 32 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a382938243825362635297327432321063a89385a3654365a265316572a4925493825362ba61321053a8b59831a6b19674a5a195a985a68582654265216598648564a9549654925491546154))).map Grid.toRows)
private def box30300_13_gram55_run0 : Option (Grid 12) := box30300_13_gram55_run0Rows.map Grid.ofRows
private theorem box30300_13_gram55_run0_eq : (box30300_13_gram54_left.bind (run row30300Orientation.signs 32 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a382938243825362635297327432321063a89385a3654365a265316572a4925493825362ba61321053a8b59831a6b19674a5a195a985a68582654265216598648564a9549654925491546154)) = box30300_13_gram55_run0 := by decide +kernel

private def box30300_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram55_run0.bind (run row30300Orientation.signs 32 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a38293824382536263529732))).map Grid.toRows)
private def box30300_13_gram55_run32 : Option (Grid 12) := box30300_13_gram55_run32Rows.map Grid.ofRows
private theorem box30300_13_gram55_run32_eq : (box30300_13_gram55_run0.bind (run row30300Orientation.signs 32 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a38293824382536263529732)) = box30300_13_gram55_run32 := by decide +kernel

private def box30300_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram55_run32.bind (run row30300Orientation.signs 3 0x826585938293))).map Grid.toRows)
private def box30300_13_gram55_run64 : Option (Grid 12) := box30300_13_gram55_run64Rows.map Grid.ofRows
private theorem box30300_13_gram55_run64_eq : (box30300_13_gram55_run32.bind (run row30300Orientation.signs 3 0x826585938293)) = box30300_13_gram55_run64 := by decide +kernel

private theorem box30300_13_gram55_run : box30300_13_gram54_left.bind (run row30300Orientation.signs 67 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a382938243825362635297327432321063a89385a3654365a265316572a4925493825362ba61321053a8b59831a6b19674a5a195a985a68582654265216598648564a9549654925491546154) = box30300_13_gram55_run64 :=
  run_from_eq row30300Orientation.signs 32 35 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a382938243825362635297327432321063a89385a3654365a265316572a4925493825362ba61321053a8b59831a6b19674a5a195a985a68582654265216598648564a9549654925491546154 box30300_13_gram55_run0_eq (run_from_eq row30300Orientation.signs 32 3 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a38293824382536263529732 box30300_13_gram55_run32_eq (box30300_13_gram55_run64_eq))

def box30300_13_gram55 : Tree 12 := .close 67 0x82658593829365838563536263523210639893b7b3a7b385a3653165ba7393825362635297323210b398639893b7b3a7b385a365316572a474a3a382938243825362635297327432321063a89385a3654365a265316572a4925493825362ba61321053a8b59831a6b19674a5a195a985a68582654265216598648564a9549654925491546154
private theorem box30300_13_gram55_checked : box30300_13_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram55_run (by decide +kernel)

private def box30300_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram54_right.bind (run row30300Orientation.signs 32 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a59385316572a4b194925481544392a3619361312075ba53a8b598b298b496819674a5a195a985a685b4657465826542653165216598648564a954a6549654a25491546154))).map Grid.toRows)
private def box30300_13_gram56_run0 : Option (Grid 12) := box30300_13_gram56_run0Rows.map Grid.ofRows
private theorem box30300_13_gram56_run0_eq : (box30300_13_gram54_right.bind (run row30300Orientation.signs 32 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a59385316572a4b194925481544392a3619361312075ba53a8b598b298b496819674a5a195a985a685b4657465826542653165216598648564a954a6549654a25491546154)) = box30300_13_gram56_run0 := by decide +kernel

private def box30300_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram56_run0.bind (run row30300Orientation.signs 32 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a593853165))).map Grid.toRows)
private def box30300_13_gram56_run32 : Option (Grid 12) := box30300_13_gram56_run32Rows.map Grid.ofRows
private theorem box30300_13_gram56_run32_eq : (box30300_13_gram56_run0.bind (run row30300Orientation.signs 32 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a593853165)) = box30300_13_gram56_run32 := by decide +kernel

private def box30300_13_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram56_run32.bind (run row30300Orientation.signs 32 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7))).map Grid.toRows)
private def box30300_13_gram56_run64 : Option (Grid 12) := box30300_13_gram56_run64Rows.map Grid.ofRows
private theorem box30300_13_gram56_run64_eq : (box30300_13_gram56_run32.bind (run row30300Orientation.signs 32 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7)) = box30300_13_gram56_run64 := by decide +kernel

private def box30300_13_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram56_run64.bind (run row30300Orientation.signs 14 0x42959273726376b19361312032106398329893b7b3a772b6719697a5))).map Grid.toRows)
private def box30300_13_gram56_run96 : Option (Grid 12) := box30300_13_gram56_run96Rows.map Grid.ofRows
private theorem box30300_13_gram56_run96_eq : (box30300_13_gram56_run64.bind (run row30300Orientation.signs 14 0x42959273726376b19361312032106398329893b7b3a772b6719697a5)) = box30300_13_gram56_run96 := by decide +kernel

private theorem box30300_13_gram56_run : box30300_13_gram54_right.bind (run row30300Orientation.signs 110 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a59385316572a4b194925481544392a3619361312075ba53a8b598b298b496819674a5a195a985a685b4657465826542653165216598648564a954a6549654a25491546154) = box30300_13_gram56_run96 :=
  run_from_eq row30300Orientation.signs 32 78 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a59385316572a4b194925481544392a3619361312075ba53a8b598b298b496819674a5a195a985a685b4657465826542653165216598648564a954a6549654a25491546154 box30300_13_gram56_run0_eq (run_from_eq row30300Orientation.signs 32 46 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a593853165 box30300_13_gram56_run32_eq (run_from_eq row30300Orientation.signs 32 14 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7 box30300_13_gram56_run64_eq (box30300_13_gram56_run96_eq)))

def box30300_13_gram56 : Tree 12 := .close 110 0x42959273726376b19361312032106398329893b7b3a772b6719697a5a3953195b3857583718371639382536276b13120321087b96398b298329893b7b3a73195b385a36587a382937183716393825362973276a1321087b963a893b7b3a7b385a365316572a49382536297327432321074b963a893b7b3a7b385a365316572a471639382438253629732ba619361321063a872b6b29674a59385316572a4b194925481544392a3619361312075ba53a8b598b298b496819674a5a195a985a685b4657465826542653165216598648564a954a6549654a25491546154
private theorem box30300_13_gram56_checked : box30300_13_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram56_run (by decide +kernel)

def box30300_13_gram54 : Tree 12 := .split 25 0xba61a3615361a1953165a954a94253a85398a265a2549254a3619361312093b8a68574654265b16521659864856496546154 4 5 (86347689054088) box30300_13_gram55 box30300_13_gram56
private theorem box30300_13_gram54_checked : box30300_13_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram54_run box30300_13_gram54_left_eq box30300_13_gram54_right_eq box30300_13_gram55_checked box30300_13_gram56_checked

private def box30300_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram53_right.bind (run row30300Orientation.signs 4 0x81968564a6549654))).map Grid.toRows)
private def box30300_13_gram57_run0 : Option (Grid 12) := box30300_13_gram57_run0Rows.map Grid.ofRows
private theorem box30300_13_gram57_run0_eq : (box30300_13_gram53_right.bind (run row30300Orientation.signs 4 0x81968564a6549654)) = box30300_13_gram57_run0 := by decide +kernel

private theorem box30300_13_gram57_run : box30300_13_gram53_right.bind (run row30300Orientation.signs 4 0x81968564a6549654) = box30300_13_gram57_run0 :=
  box30300_13_gram57_run0_eq

private def box30300_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram57_run0 0 0 4 5 (86347689054088) false).map Grid.toRows)
private def box30300_13_gram57_left : Option (Grid 12) := box30300_13_gram57_leftRows.map Grid.ofRows
private theorem box30300_13_gram57_left_eq : splitChild? row30300Orientation.signs box30300_13_gram57_run0 0 0 4 5 (86347689054088) false = box30300_13_gram57_left := by decide +kernel

private def box30300_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram57_run0 0 0 4 5 (86347689054088) true).map Grid.toRows)
private def box30300_13_gram57_right : Option (Grid 12) := box30300_13_gram57_rightRows.map Grid.ofRows
private theorem box30300_13_gram57_right_eq : splitChild? row30300Orientation.signs box30300_13_gram57_run0 0 0 4 5 (86347689054088) true = box30300_13_gram57_right := by decide +kernel

private def box30300_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram57_left.bind (run row30300Orientation.signs 24 0x316553a85398ba61a3619361a195a954a2549254312087b993b8a986b286a68582654265216598648564965491546154))).map Grid.toRows)
private def box30300_13_gram58_run0 : Option (Grid 12) := box30300_13_gram58_run0Rows.map Grid.ofRows
private theorem box30300_13_gram58_run0_eq : (box30300_13_gram57_left.bind (run row30300Orientation.signs 24 0x316553a85398ba61a3619361a195a954a2549254312087b993b8a986b286a68582654265216598648564965491546154)) = box30300_13_gram58_run0 := by decide +kernel

private theorem box30300_13_gram58_run : box30300_13_gram57_left.bind (run row30300Orientation.signs 24 0x316553a85398ba61a3619361a195a954a2549254312087b993b8a986b286a68582654265216598648564965491546154) = box30300_13_gram58_run0 :=
  box30300_13_gram58_run0_eq

private def box30300_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram58_run0 0 0 5 6 (101943933003092) false).map Grid.toRows)
private def box30300_13_gram58_left : Option (Grid 12) := box30300_13_gram58_leftRows.map Grid.ofRows
private theorem box30300_13_gram58_left_eq : splitChild? row30300Orientation.signs box30300_13_gram58_run0 0 0 5 6 (101943933003092) false = box30300_13_gram58_left := by decide +kernel

private def box30300_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram58_run0 0 0 5 6 (101943933003092) true).map Grid.toRows)
private def box30300_13_gram58_right : Option (Grid 12) := box30300_13_gram58_rightRows.map Grid.ofRows
private theorem box30300_13_gram58_right_eq : splitChild? row30300Orientation.signs box30300_13_gram58_run0 0 0 5 6 (101943933003092) true = box30300_13_gram58_right := by decide +kernel

private def box30300_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram58_left.bind (run row30300Orientation.signs 32 0x95319321532131203210329893b7b3a7b385a3653165925453829732ba6193613120321097ba53a872a832a8b59872b6b296b196a195a985a6859385a285826542653165216598648564965461545361))).map Grid.toRows)
private def box30300_13_gram59_run0 : Option (Grid 12) := box30300_13_gram59_run0Rows.map Grid.ofRows
private theorem box30300_13_gram59_run0_eq : (box30300_13_gram58_left.bind (run row30300Orientation.signs 32 0x95319321532131203210329893b7b3a7b385a3653165925453829732ba6193613120321097ba53a872a832a8b59872b6b296b196a195a985a6859385a285826542653165216598648564965461545361)) = box30300_13_gram59_run0 := by decide +kernel

private def box30300_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram59_run0.bind (run row30300Orientation.signs 8 0x95319321532131203210329893b7b3a7))).map Grid.toRows)
private def box30300_13_gram59_run32 : Option (Grid 12) := box30300_13_gram59_run32Rows.map Grid.ofRows
private theorem box30300_13_gram59_run32_eq : (box30300_13_gram59_run0.bind (run row30300Orientation.signs 8 0x95319321532131203210329893b7b3a7)) = box30300_13_gram59_run32 := by decide +kernel

private theorem box30300_13_gram59_run : box30300_13_gram58_left.bind (run row30300Orientation.signs 40 0x95319321532131203210329893b7b3a7b385a3653165925453829732ba6193613120321097ba53a872a832a8b59872b6b296b196a195a985a6859385a285826542653165216598648564965461545361) = box30300_13_gram59_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x95319321532131203210329893b7b3a7b385a3653165925453829732ba6193613120321097ba53a872a832a8b59872b6b296b196a195a985a6859385a285826542653165216598648564965461545361 box30300_13_gram59_run0_eq (box30300_13_gram59_run32_eq)

def box30300_13_gram59 : Tree 12 := .close 40 0x95319321532131203210329893b7b3a7b385a3653165925453829732ba6193613120321097ba53a872a832a8b59872b6b296b196a195a985a6859385a285826542653165216598648564965461545361
private theorem box30300_13_gram59_checked : box30300_13_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram59_run (by decide +kernel)

private def box30300_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram58_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a832a872b6b296a365a2653165b194925481545362605276a190515021321087b963a853a8b598a6859385826542653165216598648564a65496546154))).map Grid.toRows)
private def box30300_13_gram60_run0 : Option (Grid 12) := box30300_13_gram60_run0Rows.map Grid.ofRows
private theorem box30300_13_gram60_run0_eq : (box30300_13_gram58_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a832a872b6b296a365a2653165b194925481545362605276a190515021321087b963a853a8b598a6859385826542653165216598648564a65496546154)) = box30300_13_gram60_run0 := by decide +kernel

private def box30300_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram60_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7b385a36553629732ba619361976031603210))).map Grid.toRows)
private def box30300_13_gram60_run32 : Option (Grid 12) := box30300_13_gram60_run32Rows.map Grid.ofRows
private theorem box30300_13_gram60_run32_eq : (box30300_13_gram60_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7b385a36553629732ba619361976031603210)) = box30300_13_gram60_run32 := by decide +kernel

private theorem box30300_13_gram60_run : box30300_13_gram58_right.bind (run row30300Orientation.signs 46 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a832a872b6b296a365a2653165b194925481545362605276a190515021321087b963a853a8b598a6859385826542653165216598648564a65496546154) = box30300_13_gram60_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a832a872b6b296a365a2653165b194925481545362605276a190515021321087b963a853a8b598a6859385826542653165216598648564a65496546154 box30300_13_gram60_run0_eq (box30300_13_gram60_run32_eq)

def box30300_13_gram60 : Tree 12 := .close 46 0x32103298319893b7b3a7b385a36553629732ba61936197603160321063a872a832a872b6b296a365a2653165b194925481545362605276a190515021321087b963a853a8b598a6859385826542653165216598648564a65496546154
private theorem box30300_13_gram60_checked : box30300_13_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram60_run (by decide +kernel)

def box30300_13_gram58 : Tree 12 := .split 24 0x316553a85398ba61a3619361a195a954a2549254312087b993b8a986b286a68582654265216598648564965491546154 5 6 (101943933003092) box30300_13_gram59 box30300_13_gram60
private theorem box30300_13_gram58_checked : box30300_13_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram58_run box30300_13_gram58_left_eq box30300_13_gram58_right_eq box30300_13_gram59_checked box30300_13_gram60_checked

private def box30300_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram57_right.bind (run row30300Orientation.signs 32 0x71a5746575a4a1957465a95475baa9869654a6b1ba61312096b893b8216575a4b594b194b8649854615442b6b286b4657465b265826561848564a65491548154))).map Grid.toRows)
private def box30300_13_gram61_run0 : Option (Grid 12) := box30300_13_gram61_run0Rows.map Grid.ofRows
private theorem box30300_13_gram61_run0_eq : (box30300_13_gram57_right.bind (run row30300Orientation.signs 32 0x71a5746575a4a1957465a95475baa9869654a6b1ba61312096b893b8216575a4b594b194b8649854615442b6b286b4657465b265826561848564a65491548154)) = box30300_13_gram61_run0 := by decide +kernel

private theorem box30300_13_gram61_run : box30300_13_gram57_right.bind (run row30300Orientation.signs 32 0x71a5746575a4a1957465a95475baa9869654a6b1ba61312096b893b8216575a4b594b194b8649854615442b6b286b4657465b265826561848564a65491548154) = box30300_13_gram61_run0 :=
  box30300_13_gram61_run0_eq

private def box30300_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram61_run0 0 0 5 6 (101943933003092) false).map Grid.toRows)
private def box30300_13_gram61_left : Option (Grid 12) := box30300_13_gram61_leftRows.map Grid.ofRows
private theorem box30300_13_gram61_left_eq : splitChild? row30300Orientation.signs box30300_13_gram61_run0 0 0 5 6 (101943933003092) false = box30300_13_gram61_left := by decide +kernel

private def box30300_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram61_run0 0 0 5 6 (101943933003092) true).map Grid.toRows)
private def box30300_13_gram61_right : Option (Grid 12) := box30300_13_gram61_rightRows.map Grid.ofRows
private theorem box30300_13_gram61_right_eq : splitChild? row30300Orientation.signs box30300_13_gram61_run0 0 0 5 6 (101943933003092) true = box30300_13_gram61_right := by decide +kernel

private def box30300_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram61_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a893b797b5b385b365316572a4925481546052a36153615021312074b953a8b598539897b5a685a2658265426521659864856496546154a3619361))).map Grid.toRows)
private def box30300_13_gram62_run0 : Option (Grid 12) := box30300_13_gram62_run0Rows.map Grid.ofRows
private theorem box30300_13_gram62_run0_eq : (box30300_13_gram61_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a893b797b5b385b365316572a4925481546052a36153615021312074b953a8b598539897b5a685a2658265426521659864856496546154a3619361)) = box30300_13_gram62_run0 := by decide +kernel

private def box30300_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram62_run0.bind (run row30300Orientation.signs 10 0x32103298319893b7b3a7b385a365536297329361))).map Grid.toRows)
private def box30300_13_gram62_run32 : Option (Grid 12) := box30300_13_gram62_run32Rows.map Grid.ofRows
private theorem box30300_13_gram62_run32_eq : (box30300_13_gram62_run0.bind (run row30300Orientation.signs 10 0x32103298319893b7b3a7b385a365536297329361)) = box30300_13_gram62_run32 := by decide +kernel

private theorem box30300_13_gram62_run : box30300_13_gram61_left.bind (run row30300Orientation.signs 42 0x32103298319893b7b3a7b385a3655362973293613160321063a893b797b5b385b365316572a4925481546052a36153615021312074b953a8b598539897b5a685a2658265426521659864856496546154a3619361) = box30300_13_gram62_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x32103298319893b7b3a7b385a3655362973293613160321063a893b797b5b385b365316572a4925481546052a36153615021312074b953a8b598539897b5a685a2658265426521659864856496546154a3619361 box30300_13_gram62_run0_eq (box30300_13_gram62_run32_eq)

def box30300_13_gram62 : Tree 12 := .close 42 0x32103298319893b7b3a7b385a3655362973293613160321063a893b797b5b385b365316572a4925481546052a36153615021312074b953a8b598539897b5a685a2658265426521659864856496546154a3619361
private theorem box30300_13_gram62_checked : box30300_13_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram62_run (by decide +kernel)

private def box30300_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram61_right.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594b194925481546052a6b176a1ba61b361a3619361506190515021316075ba63a8b586a376b465746582654265b165216575a498648564a6549654615460525061))).map Grid.toRows)
private def box30300_13_gram63_run0 : Option (Grid 12) := box30300_13_gram63_run0Rows.map Grid.ofRows
private theorem box30300_13_gram63_run0_eq : (box30300_13_gram61_right.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594b194925481546052a6b176a1ba61b361a3619361506190515021316075ba63a8b586a376b465746582654265b165216575a498648564a6549654615460525061)) = box30300_13_gram63_run0 := by decide +kernel

private def box30300_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram63_run0.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594))).map Grid.toRows)
private def box30300_13_gram63_run32 : Option (Grid 12) := box30300_13_gram63_run32Rows.map Grid.ofRows
private theorem box30300_13_gram63_run32_eq : (box30300_13_gram63_run0.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594)) = box30300_13_gram63_run32 := by decide +kernel

private def box30300_13_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram63_run32.bind (run row30300Orientation.signs 19 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8))).map Grid.toRows)
private def box30300_13_gram63_run64 : Option (Grid 12) := box30300_13_gram63_run64Rows.map Grid.ofRows
private theorem box30300_13_gram63_run64_eq : (box30300_13_gram63_run32.bind (run row30300Orientation.signs 19 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8)) = box30300_13_gram63_run64 := by decide +kernel

private theorem box30300_13_gram63_run : box30300_13_gram61_right.bind (run row30300Orientation.signs 83 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594b194925481546052a6b176a1ba61b361a3619361506190515021316075ba63a8b586a376b465746582654265b165216575a498648564a6549654615460525061) = box30300_13_gram63_run64 :=
  run_from_eq row30300Orientation.signs 32 51 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594b194925481546052a6b176a1ba61b361a3619361506190515021316075ba63a8b586a376b465746582654265b165216575a498648564a6549654615460525061 box30300_13_gram63_run0_eq (run_from_eq row30300Orientation.signs 32 19 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594 box30300_13_gram63_run32_eq (box30300_13_gram63_run64_eq))

def box30300_13_gram63 : Tree 12 := .close 83 0x92312130312032103298319893b7b376b3859763536276b193613290716031607130712063a8539893b731967096b37697b5b38575a4708380926052a6b176a15361506190513160712075ba87b963a853a8539893b772b67096b37697b57465b26575a4b594b194925481546052a6b176a1ba61b361a3619361506190515021316075ba63a8b586a376b465746582654265b165216575a498648564a6549654615460525061
private theorem box30300_13_gram63_checked : box30300_13_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram63_run (by decide +kernel)

def box30300_13_gram61 : Tree 12 := .split 32 0x71a5746575a4a1957465a95475baa9869654a6b1ba61312096b893b8216575a4b594b194b8649854615442b6b286b4657465b265826561848564a65491548154 5 6 (101943933003092) box30300_13_gram62 box30300_13_gram63
private theorem box30300_13_gram61_checked : box30300_13_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram61_run box30300_13_gram61_left_eq box30300_13_gram61_right_eq box30300_13_gram62_checked box30300_13_gram63_checked

def box30300_13_gram57 : Tree 12 := .split 4 0x81968564a6549654 4 5 (86347689054088) box30300_13_gram58 box30300_13_gram61
private theorem box30300_13_gram57_checked : box30300_13_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram57_run box30300_13_gram57_left_eq box30300_13_gram57_right_eq box30300_13_gram58_checked box30300_13_gram61_checked

def box30300_13_gram53 : Tree 12 := .split 6 0xb594b194b4652194a6549154 5 6 (96993156943041) box30300_13_gram54 box30300_13_gram57
private theorem box30300_13_gram53_checked : box30300_13_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram53_run box30300_13_gram53_left_eq box30300_13_gram53_right_eq box30300_13_gram54_checked box30300_13_gram57_checked

def box30300_13_gram45 : Tree 12 := .split 1 0xa654 4 5 (81014471149383) box30300_13_gram46 box30300_13_gram53
theorem box30300_13_gram45_checked : box30300_13_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram45_run box30300_13_gram45_left_eq box30300_13_gram45_right_eq box30300_13_gram46_checked box30300_13_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
