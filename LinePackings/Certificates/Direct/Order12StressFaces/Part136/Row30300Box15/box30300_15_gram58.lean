module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram57_left.bind (run row30300Orientation.signs 2 0x2194a254))).map Grid.toRows)
private def box30300_15_gram58_run0 : Option (Grid 12) := box30300_15_gram58_run0Rows.map Grid.ofRows
private theorem box30300_15_gram58_run0_eq : (box30300_15_gram57_left.bind (run row30300Orientation.signs 2 0x2194a254)) = box30300_15_gram58_run0 := by decide +kernel

private theorem box30300_15_gram58_run : box30300_15_gram57_left.bind (run row30300Orientation.signs 2 0x2194a254) = box30300_15_gram58_run0 :=
  box30300_15_gram58_run0_eq

private def box30300_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram58_run0 0 0 5 6 (97497333125897) false).map Grid.toRows)
private def box30300_15_gram58_left : Option (Grid 12) := box30300_15_gram58_leftRows.map Grid.ofRows
private theorem box30300_15_gram58_left_eq : splitChild? row30300Orientation.signs box30300_15_gram58_run0 0 0 5 6 (97497333125897) false = box30300_15_gram58_left := by decide +kernel

private def box30300_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram58_run0 0 0 5 6 (97497333125897) true).map Grid.toRows)
private def box30300_15_gram58_right : Option (Grid 12) := box30300_15_gram58_rightRows.map Grid.ofRows
private theorem box30300_15_gram58_right_eq : splitChild? row30300Orientation.signs box30300_15_gram58_run0 0 0 5 6 (97497333125897) true = box30300_15_gram58_right := by decide +kernel

private def box30300_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram58_left.bind (run row30300Orientation.signs 14 0x5398a961b561a3619361312093b8a68521659864856496546154a652))).map Grid.toRows)
private def box30300_15_gram59_run0 : Option (Grid 12) := box30300_15_gram59_run0Rows.map Grid.ofRows
private theorem box30300_15_gram59_run0_eq : (box30300_15_gram58_left.bind (run row30300Orientation.signs 14 0x5398a961b561a3619361312093b8a68521659864856496546154a652)) = box30300_15_gram59_run0 := by decide +kernel

private theorem box30300_15_gram59_run : box30300_15_gram58_left.bind (run row30300Orientation.signs 14 0x5398a961b561a3619361312093b8a68521659864856496546154a652) = box30300_15_gram59_run0 :=
  box30300_15_gram59_run0_eq

private def box30300_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram59_run0 0 0 4 5 (76184949871655) false).map Grid.toRows)
private def box30300_15_gram59_left : Option (Grid 12) := box30300_15_gram59_leftRows.map Grid.ofRows
private theorem box30300_15_gram59_left_eq : splitChild? row30300Orientation.signs box30300_15_gram59_run0 0 0 4 5 (76184949871655) false = box30300_15_gram59_left := by decide +kernel

private def box30300_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram59_run0 0 0 4 5 (76184949871655) true).map Grid.toRows)
private def box30300_15_gram59_right : Option (Grid 12) := box30300_15_gram59_rightRows.map Grid.ofRows
private theorem box30300_15_gram59_right_eq : splitChild? row30300Orientation.signs box30300_15_gram59_run0 0 0 4 5 (76184949871655) true = box30300_15_gram59_right := by decide +kernel

private def box30300_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram59_left.bind (run row30300Orientation.signs 26 0x658353626352321031b8b3a7a365815421545362ba61321053a831a6b1968196a195a985a685426598648564a954965491546154))).map Grid.toRows)
private def box30300_15_gram60_run0 : Option (Grid 12) := box30300_15_gram60_run0Rows.map Grid.ofRows
private theorem box30300_15_gram60_run0_eq : (box30300_15_gram59_left.bind (run row30300Orientation.signs 26 0x658353626352321031b8b3a7a365815421545362ba61321053a831a6b1968196a195a985a685426598648564a954965491546154)) = box30300_15_gram60_run0 := by decide +kernel

private theorem box30300_15_gram60_run : box30300_15_gram59_left.bind (run row30300Orientation.signs 26 0x658353626352321031b8b3a7a365815421545362ba61321053a831a6b1968196a195a985a685426598648564a954965491546154) = box30300_15_gram60_run0 :=
  box30300_15_gram60_run0_eq

def box30300_15_gram60 : Tree 12 := .close 26 0x658353626352321031b8b3a7a365815421545362ba61321053a831a6b1968196a195a985a685426598648564a954965491546154
private theorem box30300_15_gram60_checked : box30300_15_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram60_run (by decide +kernel)

private def box30300_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram59_right.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4938253627432321093854365316572a492542154ba615361312053a8b598b496b196a195a985a685746582654265216598648564a954a6549654a25491546154))).map Grid.toRows)
private def box30300_15_gram61_run0 : Option (Grid 12) := box30300_15_gram61_run0Rows.map Grid.ofRows
private theorem box30300_15_gram61_run0_eq : (box30300_15_gram59_right.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4938253627432321093854365316572a492542154ba615361312053a8b598b496b196a195a985a685746582654265216598648564a954a6549654a25491546154)) = box30300_15_gram61_run0 := by decide +kernel

private def box30300_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram61_run0.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4))).map Grid.toRows)
private def box30300_15_gram61_run32 : Option (Grid 12) := box30300_15_gram61_run32Rows.map Grid.ofRows
private theorem box30300_15_gram61_run32_eq : (box30300_15_gram61_run0.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4)) = box30300_15_gram61_run32 := by decide +kernel

private def box30300_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram61_run32.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432))).map Grid.toRows)
private def box30300_15_gram61_run64 : Option (Grid 12) := box30300_15_gram61_run64Rows.map Grid.ofRows
private theorem box30300_15_gram61_run64_eq : (box30300_15_gram61_run32.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432)) = box30300_15_gram61_run64 := by decide +kernel

private def box30300_15_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram61_run64.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b9))).map Grid.toRows)
private def box30300_15_gram61_run96 : Option (Grid 12) := box30300_15_gram61_run96Rows.map Grid.ofRows
private theorem box30300_15_gram61_run96_eq : (box30300_15_gram61_run64.bind (run row30300Orientation.signs 32 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b9)) = box30300_15_gram61_run96 := by decide +kernel

private def box30300_15_gram61_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram61_run96.bind (run row30300Orientation.signs 14 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a7))).map Grid.toRows)
private def box30300_15_gram61_run128 : Option (Grid 12) := box30300_15_gram61_run128Rows.map Grid.ofRows
private theorem box30300_15_gram61_run128_eq : (box30300_15_gram61_run96.bind (run row30300Orientation.signs 14 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a7)) = box30300_15_gram61_run128 := by decide +kernel

private theorem box30300_15_gram61_run : box30300_15_gram59_right.bind (run row30300Orientation.signs 142 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4938253627432321093854365316572a492542154ba615361312053a8b598b496b196a195a985a685746582654265216598648564a954a6549654a25491546154) = box30300_15_gram61_run128 :=
  run_from_eq row30300Orientation.signs 32 110 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4938253627432321093854365316572a492542154ba615361312053a8b598b496b196a195a985a685746582654265216598648564a954a6549654a25491546154 box30300_15_gram61_run0_eq (run_from_eq row30300Orientation.signs 32 78 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4 box30300_15_gram61_run32_eq (run_from_eq row30300Orientation.signs 32 46 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432 box30300_15_gram61_run64_eq (run_from_eq row30300Orientation.signs 32 14 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b9 box30300_15_gram61_run96_eq (box30300_15_gram61_run128_eq))))

private def box30300_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram61_run128 0 0 5 6 (92667264470733) false).map Grid.toRows)
private def box30300_15_gram61_left : Option (Grid 12) := box30300_15_gram61_leftRows.map Grid.ofRows
private theorem box30300_15_gram61_left_eq : splitChild? row30300Orientation.signs box30300_15_gram61_run128 0 0 5 6 (92667264470733) false = box30300_15_gram61_left := by decide +kernel

private def box30300_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram61_run128 0 0 5 6 (92667264470733) true).map Grid.toRows)
private def box30300_15_gram61_right : Option (Grid 12) := box30300_15_gram61_rightRows.map Grid.ofRows
private theorem box30300_15_gram61_right_eq : splitChild? row30300Orientation.signs box30300_15_gram61_run128 0 0 5 6 (92667264470733) true = box30300_15_gram61_right := by decide +kernel

private def box30300_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram61_left.bind (run row30300Orientation.signs 14 0x8653536263528532321053a863858265316521658564615453623210))).map Grid.toRows)
private def box30300_15_gram62_run0 : Option (Grid 12) := box30300_15_gram62_run0Rows.map Grid.ofRows
private theorem box30300_15_gram62_run0_eq : (box30300_15_gram61_left.bind (run row30300Orientation.signs 14 0x8653536263528532321053a863858265316521658564615453623210)) = box30300_15_gram62_run0 := by decide +kernel

private theorem box30300_15_gram62_run : box30300_15_gram61_left.bind (run row30300Orientation.signs 14 0x8653536263528532321053a863858265316521658564615453623210) = box30300_15_gram62_run0 :=
  box30300_15_gram62_run0_eq

def box30300_15_gram62 : Tree 12 := .close 14 0x8653536263528532321053a863858265316521658564615453623210
private theorem box30300_15_gram62_checked : box30300_15_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram62_run (by decide +kernel)

private def box30300_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram61_right.bind (run row30300Orientation.signs 19 0xa8323210329893b7b3a7b385a365a26582653165216598648564a6549654615497835362b561))).map Grid.toRows)
private def box30300_15_gram63_run0 : Option (Grid 12) := box30300_15_gram63_run0Rows.map Grid.ofRows
private theorem box30300_15_gram63_run0_eq : (box30300_15_gram61_right.bind (run row30300Orientation.signs 19 0xa8323210329893b7b3a7b385a365a26582653165216598648564a6549654615497835362b561)) = box30300_15_gram63_run0 := by decide +kernel

private theorem box30300_15_gram63_run : box30300_15_gram61_right.bind (run row30300Orientation.signs 19 0xa8323210329893b7b3a7b385a365a26582653165216598648564a6549654615497835362b561) = box30300_15_gram63_run0 :=
  box30300_15_gram63_run0_eq

def box30300_15_gram63 : Tree 12 := .close 19 0xa8323210329893b7b3a7b385a365a26582653165216598648564a6549654615497835362b561
private theorem box30300_15_gram63_checked : box30300_15_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram63_run (by decide +kernel)

def box30300_15_gram61 : Tree 12 := .split 142 0x639893b7b3a7a36531659783ba7393825362321087b9b39893b7b3a787a3ba73973263a8b39893b7b3a7a365316572a4ba739382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a8b39893b7b3a7a365316572a4ba7393824382536297327432321074b963a893b7b3a7b385a365316572a453629732743274b972a4ba739382438297327432321074b963a893b7b3a7b385a365316572a493824382536297327432321074b963a893b7b3a7b385a36531659382438253629732321063a8a3654365316572a4938253627432321093854365316572a492542154ba615361312053a8b598b496b196a195a985a685746582654265216598648564a954a6549654a25491546154 5 6 (92667264470733) box30300_15_gram62 box30300_15_gram63
private theorem box30300_15_gram61_checked : box30300_15_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram61_run box30300_15_gram61_left_eq box30300_15_gram61_right_eq box30300_15_gram62_checked box30300_15_gram63_checked

def box30300_15_gram59 : Tree 12 := .split 14 0x5398a961b561a3619361312093b8a68521659864856496546154a652 4 5 (76184949871655) box30300_15_gram60 box30300_15_gram61
private theorem box30300_15_gram59_checked : box30300_15_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram59_run box30300_15_gram59_left_eq box30300_15_gram59_right_eq box30300_15_gram60_checked box30300_15_gram61_checked

private def box30300_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram58_right.bind (run row30300Orientation.signs 3 0x93b898649654))).map Grid.toRows)
private def box30300_15_gram64_run0 : Option (Grid 12) := box30300_15_gram64_run0Rows.map Grid.ofRows
private theorem box30300_15_gram64_run0_eq : (box30300_15_gram58_right.bind (run row30300Orientation.signs 3 0x93b898649654)) = box30300_15_gram64_run0 := by decide +kernel

private theorem box30300_15_gram64_run : box30300_15_gram58_right.bind (run row30300Orientation.signs 3 0x93b898649654) = box30300_15_gram64_run0 :=
  box30300_15_gram64_run0_eq

private def box30300_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram64_run0 0 0 4 5 (76184949871655) false).map Grid.toRows)
private def box30300_15_gram64_left : Option (Grid 12) := box30300_15_gram64_leftRows.map Grid.ofRows
private theorem box30300_15_gram64_left_eq : splitChild? row30300Orientation.signs box30300_15_gram64_run0 0 0 4 5 (76184949871655) false = box30300_15_gram64_left := by decide +kernel

private def box30300_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram64_run0 0 0 4 5 (76184949871655) true).map Grid.toRows)
private def box30300_15_gram64_right : Option (Grid 12) := box30300_15_gram64_rightRows.map Grid.ofRows
private theorem box30300_15_gram64_right_eq : splitChild? row30300Orientation.signs box30300_15_gram64_run0 0 0 4 5 (76184949871655) true = box30300_15_gram64_right := by decide +kernel

private def box30300_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram64_left.bind (run row30300Orientation.signs 22 0x63a8a3655362321031655362321031655362321053a8a961a361312031a6a68521658564a954a654a1546154))).map Grid.toRows)
private def box30300_15_gram65_run0 : Option (Grid 12) := box30300_15_gram65_run0Rows.map Grid.ofRows
private theorem box30300_15_gram65_run0_eq : (box30300_15_gram64_left.bind (run row30300Orientation.signs 22 0x63a8a3655362321031655362321031655362321053a8a961a361312031a6a68521658564a954a654a1546154)) = box30300_15_gram65_run0 := by decide +kernel

private theorem box30300_15_gram65_run : box30300_15_gram64_left.bind (run row30300Orientation.signs 22 0x63a8a3655362321031655362321031655362321053a8a961a361312031a6a68521658564a954a654a1546154) = box30300_15_gram65_run0 :=
  box30300_15_gram65_run0_eq

private def box30300_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram65_run0 0 0 5 6 (102327401781061) false).map Grid.toRows)
private def box30300_15_gram65_left : Option (Grid 12) := box30300_15_gram65_leftRows.map Grid.ofRows
private theorem box30300_15_gram65_left_eq : splitChild? row30300Orientation.signs box30300_15_gram65_run0 0 0 5 6 (102327401781061) false = box30300_15_gram65_left := by decide +kernel

private def box30300_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram65_run0 0 0 5 6 (102327401781061) true).map Grid.toRows)
private def box30300_15_gram65_right : Option (Grid 12) := box30300_15_gram65_rightRows.map Grid.ofRows
private theorem box30300_15_gram65_right_eq : splitChild? row30300Orientation.signs box30300_15_gram65_run0 0 0 5 6 (102327401781061) true = box30300_15_gram65_right := by decide +kernel

private def box30300_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram65_left.bind (run row30300Orientation.signs 22 0x8643438263524352321063a853a832a831a6a195a985a685a285a36582654265216598648564965461545362))).map Grid.toRows)
private def box30300_15_gram66_run0 : Option (Grid 12) := box30300_15_gram66_run0Rows.map Grid.ofRows
private theorem box30300_15_gram66_run0_eq : (box30300_15_gram65_left.bind (run row30300Orientation.signs 22 0x8643438263524352321063a853a832a831a6a195a985a685a285a36582654265216598648564965461545362)) = box30300_15_gram66_run0 := by decide +kernel

private theorem box30300_15_gram66_run : box30300_15_gram65_left.bind (run row30300Orientation.signs 22 0x8643438263524352321063a853a832a831a6a195a985a685a285a36582654265216598648564965461545362) = box30300_15_gram66_run0 :=
  box30300_15_gram66_run0_eq

def box30300_15_gram66 : Tree 12 := .close 22 0x8643438263524352321063a853a832a831a6a195a985a685a285a36582654265216598648564965461545362
private theorem box30300_15_gram66_checked : box30300_15_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram66_run (by decide +kernel)

private def box30300_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram65_right.bind (run row30300Orientation.signs 21 0xa65353626352a3613120321063a853a832a8a195a985a685a365a2658265316521658564a65461545362))).map Grid.toRows)
private def box30300_15_gram67_run0 : Option (Grid 12) := box30300_15_gram67_run0Rows.map Grid.ofRows
private theorem box30300_15_gram67_run0_eq : (box30300_15_gram65_right.bind (run row30300Orientation.signs 21 0xa65353626352a3613120321063a853a832a8a195a985a685a365a2658265316521658564a65461545362)) = box30300_15_gram67_run0 := by decide +kernel

private theorem box30300_15_gram67_run : box30300_15_gram65_right.bind (run row30300Orientation.signs 21 0xa65353626352a3613120321063a853a832a8a195a985a685a365a2658265316521658564a65461545362) = box30300_15_gram67_run0 :=
  box30300_15_gram67_run0_eq

def box30300_15_gram67 : Tree 12 := .close 21 0xa65353626352a3613120321063a853a832a8a195a985a685a365a2658265316521658564a65461545362
private theorem box30300_15_gram67_checked : box30300_15_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram67_run (by decide +kernel)

def box30300_15_gram65 : Tree 12 := .split 22 0x63a8a3655362321031655362321031655362321053a8a961a361312031a6a68521658564a954a654a1546154 5 6 (102327401781061) box30300_15_gram66 box30300_15_gram67
private theorem box30300_15_gram65_checked : box30300_15_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram65_run box30300_15_gram65_left_eq box30300_15_gram65_right_eq box30300_15_gram66_checked box30300_15_gram67_checked

private def box30300_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram64_right.bind (run row30300Orientation.signs 32 0x63a8a3655362321063a8a3653165536263a8a3655362321031655362321031655361316053a8539892546052a361936150613120a986a685426521658564a954a6549654a254a15491546154))).map Grid.toRows)
private def box30300_15_gram68_run0 : Option (Grid 12) := box30300_15_gram68_run0Rows.map Grid.ofRows
private theorem box30300_15_gram68_run0_eq : (box30300_15_gram64_right.bind (run row30300Orientation.signs 32 0x63a8a3655362321063a8a3653165536263a8a3655362321031655362321031655361316053a8539892546052a361936150613120a986a685426521658564a954a6549654a254a15491546154)) = box30300_15_gram68_run0 := by decide +kernel

private def box30300_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram68_run0.bind (run row30300Orientation.signs 6 0x63a8a3655362321063a8a365))).map Grid.toRows)
private def box30300_15_gram68_run32 : Option (Grid 12) := box30300_15_gram68_run32Rows.map Grid.ofRows
private theorem box30300_15_gram68_run32_eq : (box30300_15_gram68_run0.bind (run row30300Orientation.signs 6 0x63a8a3655362321063a8a365)) = box30300_15_gram68_run32 := by decide +kernel

private theorem box30300_15_gram68_run : box30300_15_gram64_right.bind (run row30300Orientation.signs 38 0x63a8a3655362321063a8a3653165536263a8a3655362321031655362321031655361316053a8539892546052a361936150613120a986a685426521658564a954a6549654a254a15491546154) = box30300_15_gram68_run32 :=
  run_from_eq row30300Orientation.signs 32 6 0x63a8a3655362321063a8a3653165536263a8a3655362321031655362321031655361316053a8539892546052a361936150613120a986a685426521658564a954a6549654a254a15491546154 box30300_15_gram68_run0_eq (box30300_15_gram68_run32_eq)

private def box30300_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram68_run32 0 0 5 6 (102327401781061) false).map Grid.toRows)
private def box30300_15_gram68_left : Option (Grid 12) := box30300_15_gram68_leftRows.map Grid.ofRows
private theorem box30300_15_gram68_left_eq : splitChild? row30300Orientation.signs box30300_15_gram68_run32 0 0 5 6 (102327401781061) false = box30300_15_gram68_left := by decide +kernel

private def box30300_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram68_run32 0 0 5 6 (102327401781061) true).map Grid.toRows)
private def box30300_15_gram68_right : Option (Grid 12) := box30300_15_gram68_rightRows.map Grid.ofRows
private theorem box30300_15_gram68_right_eq : splitChild? row30300Orientation.signs box30300_15_gram68_run32 0 0 5 6 (102327401781061) true = box30300_15_gram68_right := by decide +kernel

private def box30300_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram68_left.bind (run row30300Orientation.signs 32 0x9531312093b853a832a8a3b793b7b3a7b385a365a2653165938253629732ba6193613120321063a853a872a832a8b598b896b196a195a985a6859385a285a36582653165216598648564965461545362))).map Grid.toRows)
private def box30300_15_gram69_run0 : Option (Grid 12) := box30300_15_gram69_run0Rows.map Grid.ofRows
private theorem box30300_15_gram69_run0_eq : (box30300_15_gram68_left.bind (run row30300Orientation.signs 32 0x9531312093b853a832a8a3b793b7b3a7b385a365a2653165938253629732ba6193613120321063a853a872a832a8b598b896b196a195a985a6859385a285a36582653165216598648564965461545362)) = box30300_15_gram69_run0 := by decide +kernel

private def box30300_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram69_run0.bind (run row30300Orientation.signs 8 0x9531312093b853a832a8a3b793b7b3a7))).map Grid.toRows)
private def box30300_15_gram69_run32 : Option (Grid 12) := box30300_15_gram69_run32Rows.map Grid.ofRows
private theorem box30300_15_gram69_run32_eq : (box30300_15_gram69_run0.bind (run row30300Orientation.signs 8 0x9531312093b853a832a8a3b793b7b3a7)) = box30300_15_gram69_run32 := by decide +kernel

private theorem box30300_15_gram69_run : box30300_15_gram68_left.bind (run row30300Orientation.signs 40 0x9531312093b853a832a8a3b793b7b3a7b385a365a2653165938253629732ba6193613120321063a853a872a832a8b598b896b196a195a985a6859385a285a36582653165216598648564965461545362) = box30300_15_gram69_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x9531312093b853a832a8a3b793b7b3a7b385a365a2653165938253629732ba6193613120321063a853a872a832a8b598b896b196a195a985a6859385a285a36582653165216598648564965461545362 box30300_15_gram69_run0_eq (box30300_15_gram69_run32_eq)

def box30300_15_gram69 : Tree 12 := .close 40 0x9531312093b853a832a8a3b793b7b3a7b385a365a2653165938253629732ba6193613120321063a853a872a832a8b598b896b196a195a985a6859385a285a36582653165216598648564965461545362
private theorem box30300_15_gram69_checked : box30300_15_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram69_run (by decide +kernel)

private def box30300_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram68_right.bind (run row30300Orientation.signs 32 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365a2653165925453629732ba6193613160321063a853a872a8b59872b6b896b196b286a6859385a365826542653165216598648564a65496546154536260525061))).map Grid.toRows)
private def box30300_15_gram70_run0 : Option (Grid 12) := box30300_15_gram70_run0Rows.map Grid.ofRows
private theorem box30300_15_gram70_run0_eq : (box30300_15_gram68_right.bind (run row30300Orientation.signs 32 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365a2653165925453629732ba6193613160321063a853a872a8b59872b6b896b196b286a6859385a365826542653165216598648564a65496546154536260525061)) = box30300_15_gram70_run0 := by decide +kernel

private def box30300_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram70_run0.bind (run row30300Orientation.signs 23 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365))).map Grid.toRows)
private def box30300_15_gram70_run32 : Option (Grid 12) := box30300_15_gram70_run32Rows.map Grid.ofRows
private theorem box30300_15_gram70_run32_eq : (box30300_15_gram70_run0.bind (run row30300Orientation.signs 23 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365)) = box30300_15_gram70_run32 := by decide +kernel

private theorem box30300_15_gram70_run : box30300_15_gram68_right.bind (run row30300Orientation.signs 55 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365a2653165925453629732ba6193613160321063a853a872a8b59872b6b896b196b286a6859385a365826542653165216598648564a65496546154536260525061) = box30300_15_gram70_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365a2653165925453629732ba6193613160321063a853a872a8b59872b6b896b196b286a6859385a365826542653165216598648564a65496546154536260525061 box30300_15_gram70_run0_eq (box30300_15_gram70_run32_eq)

def box30300_15_gram70 : Tree 12 := .close 55 0x932121303120329893b7b3a73195b385ba65a365a65353626352973293613120321063a832a893b7b3a7b385a365a2653165925453629732ba6193613160321063a853a872a8b59872b6b896b196b286a6859385a365826542653165216598648564a65496546154536260525061
private theorem box30300_15_gram70_checked : box30300_15_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram70_run (by decide +kernel)

def box30300_15_gram68 : Tree 12 := .split 38 0x63a8a3655362321063a8a3653165536263a8a3655362321031655362321031655361316053a8539892546052a361936150613120a986a685426521658564a954a6549654a254a15491546154 5 6 (102327401781061) box30300_15_gram69 box30300_15_gram70
private theorem box30300_15_gram68_checked : box30300_15_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram68_run box30300_15_gram68_left_eq box30300_15_gram68_right_eq box30300_15_gram69_checked box30300_15_gram70_checked

def box30300_15_gram64 : Tree 12 := .split 3 0x93b898649654 4 5 (76184949871655) box30300_15_gram65 box30300_15_gram68
private theorem box30300_15_gram64_checked : box30300_15_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram64_run box30300_15_gram64_left_eq box30300_15_gram64_right_eq box30300_15_gram65_checked box30300_15_gram68_checked

def box30300_15_gram58 : Tree 12 := .split 2 0x2194a254 5 6 (97497333125897) box30300_15_gram59 box30300_15_gram64
theorem box30300_15_gram58_checked : box30300_15_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram58_run box30300_15_gram58_left_eq box30300_15_gram58_right_eq box30300_15_gram59_checked box30300_15_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
