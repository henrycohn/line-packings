module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_11_gram57_run : box27773_11_gram56_left.bind (run row27773Orientation.signs 0 0x0) = box27773_11_gram56_left :=
  run_from_zero row27773Orientation.signs 0 box27773_11_gram56_left

private def box27773_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram56_left 0 0 0 5 (141247229609602) false).map Grid.toRows)
private def box27773_11_gram57_left : Option (Grid 12) := box27773_11_gram57_leftRows.map Grid.ofRows
private theorem box27773_11_gram57_left_eq : splitChild? row27773Orientation.signs box27773_11_gram56_left 0 0 0 5 (141247229609602) false = box27773_11_gram57_left := by decide +kernel

private def box27773_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram56_left 0 0 0 5 (141247229609602) true).map Grid.toRows)
private def box27773_11_gram57_right : Option (Grid 12) := box27773_11_gram57_rightRows.map Grid.ofRows
private theorem box27773_11_gram57_right_eq : splitChild? row27773Orientation.signs box27773_11_gram56_left 0 0 0 5 (141247229609602) true = box27773_11_gram57_right := by decide +kernel

private def box27773_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram57_left.bind (run row27773Orientation.signs 1 0x7642))).map Grid.toRows)
private def box27773_11_gram58_run0 : Option (Grid 12) := box27773_11_gram58_run0Rows.map Grid.ofRows
private theorem box27773_11_gram58_run0_eq : (box27773_11_gram57_left.bind (run row27773Orientation.signs 1 0x7642)) = box27773_11_gram58_run0 := by decide +kernel

private theorem box27773_11_gram58_run : box27773_11_gram57_left.bind (run row27773Orientation.signs 1 0x7642) = box27773_11_gram58_run0 :=
  box27773_11_gram58_run0_eq

private def box27773_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram58_run0 0 0 1 2 (41614309046434) false).map Grid.toRows)
private def box27773_11_gram58_left : Option (Grid 12) := box27773_11_gram58_leftRows.map Grid.ofRows
private theorem box27773_11_gram58_left_eq : splitChild? row27773Orientation.signs box27773_11_gram58_run0 0 0 1 2 (41614309046434) false = box27773_11_gram58_left := by decide +kernel

private def box27773_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram58_run0 0 0 1 2 (41614309046434) true).map Grid.toRows)
private def box27773_11_gram58_right : Option (Grid 12) := box27773_11_gram58_rightRows.map Grid.ofRows
private theorem box27773_11_gram58_right_eq : splitChild? row27773Orientation.signs box27773_11_gram58_run0 0 0 1 2 (41614309046434) true = box27773_11_gram58_right := by decide +kernel

private def box27773_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram58_left.bind (run row27773Orientation.signs 14 0xa2b6a6217621a265b2646152a281a671827142517621612052103210))).map Grid.toRows)
private def box27773_11_gram59_run0 : Option (Grid 12) := box27773_11_gram59_run0Rows.map Grid.ofRows
private theorem box27773_11_gram59_run0_eq : (box27773_11_gram58_left.bind (run row27773Orientation.signs 14 0xa2b6a6217621a265b2646152a281a671827142517621612052103210)) = box27773_11_gram59_run0 := by decide +kernel

private theorem box27773_11_gram59_run : box27773_11_gram58_left.bind (run row27773Orientation.signs 14 0xa2b6a6217621a265b2646152a281a671827142517621612052103210) = box27773_11_gram59_run0 :=
  box27773_11_gram59_run0_eq

private def box27773_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram59_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27773_11_gram59_left : Option (Grid 12) := box27773_11_gram59_leftRows.map Grid.ofRows
private theorem box27773_11_gram59_left_eq : splitChild? row27773Orientation.signs box27773_11_gram59_run0 0 0 0 5 (130084915540918) false = box27773_11_gram59_left := by decide +kernel

private def box27773_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram59_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27773_11_gram59_right : Option (Grid 12) := box27773_11_gram59_rightRows.map Grid.ofRows
private theorem box27773_11_gram59_right_eq : splitChild? row27773Orientation.signs box27773_11_gram59_run0 0 0 0 5 (130084915540918) true = box27773_11_gram59_right := by decide +kernel

private def box27773_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram59_left.bind (run row27773Orientation.signs 32 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152a0527642704285328132a2818271a62175214350a2b64276a4657564b26470647154615464726352a15260527532813242514051852175217321325053105210))).map Grid.toRows)
private def box27773_11_gram60_run0 : Option (Grid 12) := box27773_11_gram60_run0Rows.map Grid.ofRows
private theorem box27773_11_gram60_run0_eq : (box27773_11_gram59_left.bind (run row27773Orientation.signs 32 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152a0527642704285328132a2818271a62175214350a2b64276a4657564b26470647154615464726352a15260527532813242514051852175217321325053105210)) = box27773_11_gram60_run0 := by decide +kernel

private def box27773_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram60_run0.bind (run row27773Orientation.signs 23 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152))).map Grid.toRows)
private def box27773_11_gram60_run32 : Option (Grid 12) := box27773_11_gram60_run32Rows.map Grid.ofRows
private theorem box27773_11_gram60_run32_eq : (box27773_11_gram60_run0.bind (run row27773Orientation.signs 23 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152)) = box27773_11_gram60_run32 := by decide +kernel

private theorem box27773_11_gram60_run : box27773_11_gram59_left.bind (run row27773Orientation.signs 55 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152a0527642704285328132a2818271a62175214350a2b64276a4657564b26470647154615464726352a15260527532813242514051852175217321325053105210) = box27773_11_gram60_run32 :=
  run_from_eq row27773Orientation.signs 32 23 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152a0527642704285328132a2818271a62175214350a2b64276a4657564b26470647154615464726352a15260527532813242514051852175217321325053105210 box27773_11_gram60_run0_eq (box27773_11_gram60_run32_eq)

def box27773_11_gram60 : Tree 12 := .close 55 0x32a8a387a2b67386a365a674736463828672764282a1a7818271a721a4506340a2b6427686a5a06571546072a152a0527642704285328132a2818271a62175214350a2b64276a4657564b26470647154615464726352a15260527532813242514051852175217321325053105210
private theorem box27773_11_gram60_checked : box27773_11_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram60_run (by decide +kernel)

private def box27773_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram59_right.bind (run row27773Orientation.signs 4 0xa2b6a62140515310))).map Grid.toRows)
private def box27773_11_gram61_run0 : Option (Grid 12) := box27773_11_gram61_run0Rows.map Grid.ofRows
private theorem box27773_11_gram61_run0_eq : (box27773_11_gram59_right.bind (run row27773Orientation.signs 4 0xa2b6a62140515310)) = box27773_11_gram61_run0 := by decide +kernel

private theorem box27773_11_gram61_run : box27773_11_gram59_right.bind (run row27773Orientation.signs 4 0xa2b6a62140515310) = box27773_11_gram61_run0 :=
  box27773_11_gram61_run0_eq

private def box27773_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram61_run0 0 0 1 2 (33555139725766) false).map Grid.toRows)
private def box27773_11_gram61_left : Option (Grid 12) := box27773_11_gram61_leftRows.map Grid.ofRows
private theorem box27773_11_gram61_left_eq : splitChild? row27773Orientation.signs box27773_11_gram61_run0 0 0 1 2 (33555139725766) false = box27773_11_gram61_left := by decide +kernel

private def box27773_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram61_run0 0 0 1 2 (33555139725766) true).map Grid.toRows)
private def box27773_11_gram61_right : Option (Grid 12) := box27773_11_gram61_rightRows.map Grid.ofRows
private theorem box27773_11_gram61_right_eq : splitChild? row27773Orientation.signs box27773_11_gram61_run0 0 0 1 2 (33555139725766) true = box27773_11_gram61_right := by decide +kernel

private def box27773_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram61_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_11_gram62_run0 : Option (Grid 12) := box27773_11_gram62_run0Rows.map Grid.ofRows
private theorem box27773_11_gram62_run0_eq : (box27773_11_gram61_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_11_gram62_run0 := by decide +kernel

private theorem box27773_11_gram62_run : box27773_11_gram61_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_11_gram62_run0 :=
  box27773_11_gram62_run0_eq

def box27773_11_gram62 : Tree 12 := .close 3 0x647242515210
private theorem box27773_11_gram62_checked : box27773_11_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram62_run (by decide +kernel)

private def box27773_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram61_right.bind (run row27773Orientation.signs 32 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a621732173a84276715461a2a352a1527532813282a1a2818271a7217621752173216150a265b26471546472a15261526052753281327032827142517521732152103210))).map Grid.toRows)
private def box27773_11_gram63_run0 : Option (Grid 12) := box27773_11_gram63_run0Rows.map Grid.ofRows
private theorem box27773_11_gram63_run0_eq : (box27773_11_gram61_right.bind (run row27773Orientation.signs 32 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a621732173a84276715461a2a352a1527532813282a1a2818271a7217621752173216150a265b26471546472a15261526052753281327032827142517521732152103210)) = box27773_11_gram63_run0 := by decide +kernel

private def box27773_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram63_run0.bind (run row27773Orientation.signs 23 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a6217321))).map Grid.toRows)
private def box27773_11_gram63_run32 : Option (Grid 12) := box27773_11_gram63_run32Rows.map Grid.ofRows
private theorem box27773_11_gram63_run32_eq : (box27773_11_gram63_run0.bind (run row27773Orientation.signs 23 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a6217321)) = box27773_11_gram63_run32 := by decide +kernel

private theorem box27773_11_gram63_run : box27773_11_gram61_right.bind (run row27773Orientation.signs 55 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a621732173a84276715461a2a352a1527532813282a1a2818271a7217621752173216150a265b26471546472a15261526052753281327032827142517521732152103210) = box27773_11_gram63_run32 :=
  run_from_eq row27773Orientation.signs 32 23 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a621732173a84276715461a2a352a1527532813282a1a2818271a7217621752173216150a265b26471546472a15261526052753281327032827142517521732152103210 box27773_11_gram63_run0_eq (box27773_11_gram63_run32_eq)

def box27773_11_gram63 : Tree 12 := .close 55 0xa053a382a06282a1a2818271a321a021a2b6a165a065715461a26072a15270427532813282a1a2818271a621732173a84276715461a2a352a1527532813282a1a2818271a7217621752173216150a265b26471546472a15261526052753281327032827142517521732152103210
private theorem box27773_11_gram63_checked : box27773_11_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram63_run (by decide +kernel)

def box27773_11_gram61 : Tree 12 := .split 4 0xa2b6a62140515310 1 2 (33555139725766) box27773_11_gram62 box27773_11_gram63
private theorem box27773_11_gram61_checked : box27773_11_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram61_run box27773_11_gram61_left_eq box27773_11_gram61_right_eq box27773_11_gram62_checked box27773_11_gram63_checked

def box27773_11_gram59 : Tree 12 := .split 14 0xa2b6a6217621a265b2646152a281a671827142517621612052103210 0 5 (130084915540918) box27773_11_gram60 box27773_11_gram61
private theorem box27773_11_gram59_checked : box27773_11_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram59_run box27773_11_gram59_left_eq box27773_11_gram59_right_eq box27773_11_gram60_checked box27773_11_gram61_checked

private def box27773_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram58_right.bind (run row27773Orientation.signs 5 0xa021a281827173213210))).map Grid.toRows)
private def box27773_11_gram64_run0 : Option (Grid 12) := box27773_11_gram64_run0Rows.map Grid.ofRows
private theorem box27773_11_gram64_run0_eq : (box27773_11_gram58_right.bind (run row27773Orientation.signs 5 0xa021a281827173213210)) = box27773_11_gram64_run0 := by decide +kernel

private theorem box27773_11_gram64_run : box27773_11_gram58_right.bind (run row27773Orientation.signs 5 0xa021a281827173213210) = box27773_11_gram64_run0 :=
  box27773_11_gram64_run0_eq

private def box27773_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram64_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27773_11_gram64_left : Option (Grid 12) := box27773_11_gram64_leftRows.map Grid.ofRows
private theorem box27773_11_gram64_left_eq : splitChild? row27773Orientation.signs box27773_11_gram64_run0 0 0 0 5 (130084915540918) false = box27773_11_gram64_left := by decide +kernel

private def box27773_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram64_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27773_11_gram64_right : Option (Grid 12) := box27773_11_gram64_rightRows.map Grid.ofRows
private theorem box27773_11_gram64_right_eq : splitChild? row27773Orientation.signs box27773_11_gram64_run0 0 0 0 5 (130084915540918) true = box27773_11_gram64_right := by decide +kernel

private def box27773_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram64_left.bind (run row27773Orientation.signs 15 0x73a8a352a721a265a621a2656150a640a495a06561526052405153105210))).map Grid.toRows)
private def box27773_11_gram65_run0 : Option (Grid 12) := box27773_11_gram65_run0Rows.map Grid.ofRows
private theorem box27773_11_gram65_run0_eq : (box27773_11_gram64_left.bind (run row27773Orientation.signs 15 0x73a8a352a721a265a621a2656150a640a495a06561526052405153105210)) = box27773_11_gram65_run0 := by decide +kernel

private theorem box27773_11_gram65_run : box27773_11_gram64_left.bind (run row27773Orientation.signs 15 0x73a8a352a721a265a621a2656150a640a495a06561526052405153105210) = box27773_11_gram65_run0 :=
  box27773_11_gram65_run0_eq

private def box27773_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram65_run0 0 0 1 2 (49673478367102) false).map Grid.toRows)
private def box27773_11_gram65_left : Option (Grid 12) := box27773_11_gram65_leftRows.map Grid.ofRows
private theorem box27773_11_gram65_left_eq : splitChild? row27773Orientation.signs box27773_11_gram65_run0 0 0 1 2 (49673478367102) false = box27773_11_gram65_left := by decide +kernel

private def box27773_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram65_run0 0 0 1 2 (49673478367102) true).map Grid.toRows)
private def box27773_11_gram65_right : Option (Grid 12) := box27773_11_gram65_rightRows.map Grid.ofRows
private theorem box27773_11_gram65_right_eq : splitChild? row27773Orientation.signs box27773_11_gram65_run0 0 0 1 2 (49673478367102) true = box27773_11_gram65_right := by decide +kernel

private def box27773_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram65_left.bind (run row27773Orientation.signs 24 0x327173a8a3877154a3527532a2818271a721732173a8a2657154a352a1527532a2818271a721a6217321612052103210))).map Grid.toRows)
private def box27773_11_gram66_run0 : Option (Grid 12) := box27773_11_gram66_run0Rows.map Grid.ofRows
private theorem box27773_11_gram66_run0_eq : (box27773_11_gram65_left.bind (run row27773Orientation.signs 24 0x327173a8a3877154a3527532a2818271a721732173a8a2657154a352a1527532a2818271a721a6217321612052103210)) = box27773_11_gram66_run0 := by decide +kernel

private theorem box27773_11_gram66_run : box27773_11_gram65_left.bind (run row27773Orientation.signs 24 0x327173a8a3877154a3527532a2818271a721732173a8a2657154a352a1527532a2818271a721a6217321612052103210) = box27773_11_gram66_run0 :=
  box27773_11_gram66_run0_eq

def box27773_11_gram66 : Tree 12 := .close 24 0x327173a8a3877154a3527532a2818271a721732173a8a2657154a352a1527532a2818271a721a6217321612052103210
private theorem box27773_11_gram66_checked : box27773_11_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram66_run (by decide +kernel)

private def box27773_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram65_right.bind (run row27773Orientation.signs 13 0xa253a38282a1a2818271a321a26571547532a621732152103210))).map Grid.toRows)
private def box27773_11_gram67_run0 : Option (Grid 12) := box27773_11_gram67_run0Rows.map Grid.ofRows
private theorem box27773_11_gram67_run0_eq : (box27773_11_gram65_right.bind (run row27773Orientation.signs 13 0xa253a38282a1a2818271a321a26571547532a621732152103210)) = box27773_11_gram67_run0 := by decide +kernel

private theorem box27773_11_gram67_run : box27773_11_gram65_right.bind (run row27773Orientation.signs 13 0xa253a38282a1a2818271a321a26571547532a621732152103210) = box27773_11_gram67_run0 :=
  box27773_11_gram67_run0_eq

def box27773_11_gram67 : Tree 12 := .close 13 0xa253a38282a1a2818271a321a26571547532a621732152103210
private theorem box27773_11_gram67_checked : box27773_11_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram67_run (by decide +kernel)

def box27773_11_gram65 : Tree 12 := .split 15 0x73a8a352a721a265a621a2656150a640a495a06561526052405153105210 1 2 (49673478367102) box27773_11_gram66 box27773_11_gram67
private theorem box27773_11_gram65_checked : box27773_11_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram65_run box27773_11_gram65_left_eq box27773_11_gram65_right_eq box27773_11_gram66_checked box27773_11_gram67_checked

private def box27773_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram64_right.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a72173217154754375327321439073a8a72171549053754375324390954073a8905382a1a721a3219540a2659053a62143509540a265905361524251405153105210))).map Grid.toRows)
private def box27773_11_gram68_run0 : Option (Grid 12) := box27773_11_gram68_run0Rows.map Grid.ofRows
private theorem box27773_11_gram68_run0_eq : (box27773_11_gram64_right.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a72173217154754375327321439073a8a72171549053754375324390954073a8905382a1a721a3219540a2659053a62143509540a265905361524251405153105210)) = box27773_11_gram68_run0 := by decide +kernel

private def box27773_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram68_run0.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a721))).map Grid.toRows)
private def box27773_11_gram68_run32 : Option (Grid 12) := box27773_11_gram68_run32Rows.map Grid.ofRows
private theorem box27773_11_gram68_run32_eq : (box27773_11_gram68_run0.bind (run row27773Orientation.signs 32 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a721)) = box27773_11_gram68_run32 := by decide +kernel

private def box27773_11_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram68_run32.bind (run row27773Orientation.signs 23 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271))).map Grid.toRows)
private def box27773_11_gram68_run64 : Option (Grid 12) := box27773_11_gram68_run64Rows.map Grid.ofRows
private theorem box27773_11_gram68_run64_eq : (box27773_11_gram68_run32.bind (run row27773Orientation.signs 23 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271)) = box27773_11_gram68_run64 := by decide +kernel

private theorem box27773_11_gram68_run : box27773_11_gram64_right.bind (run row27773Orientation.signs 87 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a72173217154754375327321439073a8a72171549053754375324390954073a8905382a1a721a3219540a2659053a62143509540a265905361524251405153105210) = box27773_11_gram68_run64 :=
  run_from_eq row27773Orientation.signs 32 55 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a72173217154754375327321439073a8a72171549053754375324390954073a8905382a1a721a3219540a2659053a62143509540a265905361524251405153105210 box27773_11_gram68_run0_eq (run_from_eq row27773Orientation.signs 32 23 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a721 box27773_11_gram68_run32_eq (box27773_11_gram68_run64_eq))

def box27773_11_gram68 : Tree 12 := .close 87 0x105353a2a38282a1a28182713271524073a8a175a2657154527342737543a35275328132713282a1a781a2818271a721732173a871547543a352a1527532813282a1a2818271a721732173a871547543a352a1527532a2818271a721732173a871547543a352a152a2818271a72173217154754375327321439073a8a72171549053754375324390954073a8905382a1a721a3219540a2659053a62143509540a265905361524251405153105210
private theorem box27773_11_gram68_checked : box27773_11_gram68.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram68_run (by decide +kernel)

def box27773_11_gram64 : Tree 12 := .split 5 0xa021a281827173213210 0 5 (130084915540918) box27773_11_gram65 box27773_11_gram68
private theorem box27773_11_gram64_checked : box27773_11_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram64_run box27773_11_gram64_left_eq box27773_11_gram64_right_eq box27773_11_gram65_checked box27773_11_gram68_checked

def box27773_11_gram58 : Tree 12 := .split 1 0x7642 1 2 (41614309046434) box27773_11_gram59 box27773_11_gram64
private theorem box27773_11_gram58_checked : box27773_11_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram58_run box27773_11_gram58_left_eq box27773_11_gram58_right_eq box27773_11_gram59_checked box27773_11_gram64_checked

private def box27773_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram57_right.bind (run row27773Orientation.signs 32 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_11_gram69_run0 : Option (Grid 12) := box27773_11_gram69_run0Rows.map Grid.ofRows
private theorem box27773_11_gram69_run0_eq : (box27773_11_gram57_right.bind (run row27773Orientation.signs 32 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310)) = box27773_11_gram69_run0 := by decide +kernel

private def box27773_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram69_run0.bind (run row27773Orientation.signs 32 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053))).map Grid.toRows)
private def box27773_11_gram69_run32 : Option (Grid 12) := box27773_11_gram69_run32Rows.map Grid.ofRows
private theorem box27773_11_gram69_run32_eq : (box27773_11_gram69_run0.bind (run row27773Orientation.signs 32 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053)) = box27773_11_gram69_run32 := by decide +kernel

private def box27773_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram69_run32.bind (run row27773Orientation.signs 9 0x503153909540509390539051405153414031))).map Grid.toRows)
private def box27773_11_gram69_run64 : Option (Grid 12) := box27773_11_gram69_run64Rows.map Grid.ofRows
private theorem box27773_11_gram69_run64_eq : (box27773_11_gram69_run32.bind (run row27773Orientation.signs 9 0x503153909540509390539051405153414031)) = box27773_11_gram69_run64 := by decide +kernel

private theorem box27773_11_gram69_run : box27773_11_gram57_right.bind (run row27773Orientation.signs 73 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310) = box27773_11_gram69_run64 :=
  run_from_eq row27773Orientation.signs 32 41 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310 box27773_11_gram69_run0_eq (run_from_eq row27773Orientation.signs 32 9 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053 box27773_11_gram69_run32_eq (box27773_11_gram69_run64_eq))

def box27773_11_gram69 : Tree 12 := .close 73 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310
private theorem box27773_11_gram69_checked : box27773_11_gram69.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram69_run (by decide +kernel)

def box27773_11_gram57 : Tree 12 := .split 0 0x0 0 5 (141247229609602) box27773_11_gram58 box27773_11_gram69
theorem box27773_11_gram57_checked : box27773_11_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram57_run box27773_11_gram57_left_eq box27773_11_gram57_right_eq box27773_11_gram58_checked box27773_11_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
