module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_12_gram61_run : box27773_12_gram60_left.bind (run row27773Orientation.signs 0 0x0) = box27773_12_gram60_left :=
  run_from_zero row27773Orientation.signs 0 box27773_12_gram60_left

private def box27773_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram60_left 0 0 0 5 (141863825270063) false).map Grid.toRows)
private def box27773_12_gram61_left : Option (Grid 12) := box27773_12_gram61_leftRows.map Grid.ofRows
private theorem box27773_12_gram61_left_eq : splitChild? row27773Orientation.signs box27773_12_gram60_left 0 0 0 5 (141863825270063) false = box27773_12_gram61_left := by decide +kernel

private def box27773_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram60_left 0 0 0 5 (141863825270063) true).map Grid.toRows)
private def box27773_12_gram61_right : Option (Grid 12) := box27773_12_gram61_rightRows.map Grid.ofRows
private theorem box27773_12_gram61_right_eq : splitChild? row27773Orientation.signs box27773_12_gram60_left 0 0 0 5 (141863825270063) true = box27773_12_gram61_right := by decide +kernel

private def box27773_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram61_left.bind (run row27773Orientation.signs 1 0x7642))).map Grid.toRows)
private def box27773_12_gram62_run0 : Option (Grid 12) := box27773_12_gram62_run0Rows.map Grid.ofRows
private theorem box27773_12_gram62_run0_eq : (box27773_12_gram61_left.bind (run row27773Orientation.signs 1 0x7642)) = box27773_12_gram62_run0 := by decide +kernel

private theorem box27773_12_gram62_run : box27773_12_gram61_left.bind (run row27773Orientation.signs 1 0x7642) = box27773_12_gram62_run0 :=
  box27773_12_gram62_run0_eq

private def box27773_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram62_run0 0 0 1 2 (42638547265097) false).map Grid.toRows)
private def box27773_12_gram62_left : Option (Grid 12) := box27773_12_gram62_leftRows.map Grid.ofRows
private theorem box27773_12_gram62_left_eq : splitChild? row27773Orientation.signs box27773_12_gram62_run0 0 0 1 2 (42638547265097) false = box27773_12_gram62_left := by decide +kernel

private def box27773_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram62_run0 0 0 1 2 (42638547265097) true).map Grid.toRows)
private def box27773_12_gram62_right : Option (Grid 12) := box27773_12_gram62_rightRows.map Grid.ofRows
private theorem box27773_12_gram62_right_eq : splitChild? row27773Orientation.signs box27773_12_gram62_run0 0 0 1 2 (42638547265097) true = box27773_12_gram62_right := by decide +kernel

private def box27773_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram62_left.bind (run row27773Orientation.signs 12 0x7621a265b2646152a281a671827142517621612052103210))).map Grid.toRows)
private def box27773_12_gram63_run0 : Option (Grid 12) := box27773_12_gram63_run0Rows.map Grid.ofRows
private theorem box27773_12_gram63_run0_eq : (box27773_12_gram62_left.bind (run row27773Orientation.signs 12 0x7621a265b2646152a281a671827142517621612052103210)) = box27773_12_gram63_run0 := by decide +kernel

private theorem box27773_12_gram63_run : box27773_12_gram62_left.bind (run row27773Orientation.signs 12 0x7621a265b2646152a281a671827142517621612052103210) = box27773_12_gram63_run0 :=
  box27773_12_gram63_run0_eq

private def box27773_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram63_run0 0 0 0 5 (130742704493633) false).map Grid.toRows)
private def box27773_12_gram63_left : Option (Grid 12) := box27773_12_gram63_leftRows.map Grid.ofRows
private theorem box27773_12_gram63_left_eq : splitChild? row27773Orientation.signs box27773_12_gram63_run0 0 0 0 5 (130742704493633) false = box27773_12_gram63_left := by decide +kernel

private def box27773_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram63_run0 0 0 0 5 (130742704493633) true).map Grid.toRows)
private def box27773_12_gram63_right : Option (Grid 12) := box27773_12_gram63_rightRows.map Grid.ofRows
private theorem box27773_12_gram63_right_eq : splitChild? row27773Orientation.signs box27773_12_gram63_run0 0 0 0 5 (130742704493633) true = box27773_12_gram63_right := by decide +kernel

private def box27773_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram63_left.bind (run row27773Orientation.signs 32 0xa053a382a05282a1a2818271a321a210a06571546072a15270428132a28182717521a2b642767154764281328271a621752142767564b2647064715461546472605275328132425140517521325053105210))).map Grid.toRows)
private def box27773_12_gram64_run0 : Option (Grid 12) := box27773_12_gram64_run0Rows.map Grid.ofRows
private theorem box27773_12_gram64_run0_eq : (box27773_12_gram63_left.bind (run row27773Orientation.signs 32 0xa053a382a05282a1a2818271a321a210a06571546072a15270428132a28182717521a2b642767154764281328271a621752142767564b2647064715461546472605275328132425140517521325053105210)) = box27773_12_gram64_run0 := by decide +kernel

private def box27773_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram64_run0.bind (run row27773Orientation.signs 9 0xa053a382a05282a1a2818271a321a210a065))).map Grid.toRows)
private def box27773_12_gram64_run32 : Option (Grid 12) := box27773_12_gram64_run32Rows.map Grid.ofRows
private theorem box27773_12_gram64_run32_eq : (box27773_12_gram64_run0.bind (run row27773Orientation.signs 9 0xa053a382a05282a1a2818271a321a210a065)) = box27773_12_gram64_run32 := by decide +kernel

private theorem box27773_12_gram64_run : box27773_12_gram63_left.bind (run row27773Orientation.signs 41 0xa053a382a05282a1a2818271a321a210a06571546072a15270428132a28182717521a2b642767154764281328271a621752142767564b2647064715461546472605275328132425140517521325053105210) = box27773_12_gram64_run32 :=
  run_from_eq row27773Orientation.signs 32 9 0xa053a382a05282a1a2818271a321a210a06571546072a15270428132a28182717521a2b642767154764281328271a621752142767564b2647064715461546472605275328132425140517521325053105210 box27773_12_gram64_run0_eq (box27773_12_gram64_run32_eq)

def box27773_12_gram64 : Tree 12 := .close 41 0xa053a382a05282a1a2818271a321a210a06571546072a15270428132a28182717521a2b642767154764281328271a621752142767564b2647064715461546472605275328132425140517521325053105210
private theorem box27773_12_gram64_checked : box27773_12_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram64_run (by decide +kernel)

private def box27773_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram63_right.bind (run row27773Orientation.signs 6 0xa2b6a621a2b6a62140515310))).map Grid.toRows)
private def box27773_12_gram65_run0 : Option (Grid 12) := box27773_12_gram65_run0Rows.map Grid.ofRows
private theorem box27773_12_gram65_run0_eq : (box27773_12_gram63_right.bind (run row27773Orientation.signs 6 0xa2b6a621a2b6a62140515310)) = box27773_12_gram65_run0 := by decide +kernel

private theorem box27773_12_gram65_run : box27773_12_gram63_right.bind (run row27773Orientation.signs 6 0xa2b6a621a2b6a62140515310) = box27773_12_gram65_run0 :=
  box27773_12_gram65_run0_eq

private def box27773_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram65_run0 0 0 1 2 (34613354374777) false).map Grid.toRows)
private def box27773_12_gram65_left : Option (Grid 12) := box27773_12_gram65_leftRows.map Grid.ofRows
private theorem box27773_12_gram65_left_eq : splitChild? row27773Orientation.signs box27773_12_gram65_run0 0 0 1 2 (34613354374777) false = box27773_12_gram65_left := by decide +kernel

private def box27773_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram65_run0 0 0 1 2 (34613354374777) true).map Grid.toRows)
private def box27773_12_gram65_right : Option (Grid 12) := box27773_12_gram65_rightRows.map Grid.ofRows
private theorem box27773_12_gram65_right_eq : splitChild? row27773Orientation.signs box27773_12_gram65_run0 0 0 1 2 (34613354374777) true = box27773_12_gram65_right := by decide +kernel

private def box27773_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram65_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_12_gram66_run0 : Option (Grid 12) := box27773_12_gram66_run0Rows.map Grid.ofRows
private theorem box27773_12_gram66_run0_eq : (box27773_12_gram65_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_12_gram66_run0 := by decide +kernel

private theorem box27773_12_gram66_run : box27773_12_gram65_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_12_gram66_run0 :=
  box27773_12_gram66_run0_eq

def box27773_12_gram66 : Tree 12 := .close 3 0x647242515210
private theorem box27773_12_gram66_checked : box27773_12_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram66_run (by decide +kernel)

private def box27773_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram65_right.bind (run row27773Orientation.signs 32 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a02173a871546372a352a15275328132a2818271a72176217521732163216150a265b26471546472a15261526052753281327032a281827142517521732152103210))).map Grid.toRows)
private def box27773_12_gram67_run0 : Option (Grid 12) := box27773_12_gram67_run0Rows.map Grid.ofRows
private theorem box27773_12_gram67_run0_eq : (box27773_12_gram65_right.bind (run row27773Orientation.signs 32 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a02173a871546372a352a15275328132a2818271a72176217521732163216150a265b26471546472a15261526052753281327032a281827142517521732152103210)) = box27773_12_gram67_run0 := by decide +kernel

private def box27773_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram67_run0.bind (run row27773Orientation.signs 32 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a021))).map Grid.toRows)
private def box27773_12_gram67_run32 : Option (Grid 12) := box27773_12_gram67_run32Rows.map Grid.ofRows
private theorem box27773_12_gram67_run32_eq : (box27773_12_gram67_run0.bind (run row27773Orientation.signs 32 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a021)) = box27773_12_gram67_run32 := by decide +kernel

private def box27773_12_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram67_run32.bind (run row27773Orientation.signs 32 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042))).map Grid.toRows)
private def box27773_12_gram67_run64 : Option (Grid 12) := box27773_12_gram67_run64Rows.map Grid.ofRows
private theorem box27773_12_gram67_run64_eq : (box27773_12_gram67_run32.bind (run row27773Orientation.signs 32 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042)) = box27773_12_gram67_run64 := by decide +kernel

private def box27773_12_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram67_run64.bind (run row27773Orientation.signs 18 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a2))).map Grid.toRows)
private def box27773_12_gram67_run96 : Option (Grid 12) := box27773_12_gram67_run96Rows.map Grid.ofRows
private theorem box27773_12_gram67_run96_eq : (box27773_12_gram67_run64.bind (run row27773Orientation.signs 18 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a2)) = box27773_12_gram67_run96 := by decide +kernel

private theorem box27773_12_gram67_run : box27773_12_gram65_right.bind (run row27773Orientation.signs 114 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a02173a871546372a352a15275328132a2818271a72176217521732163216150a265b26471546472a15261526052753281327032a281827142517521732152103210) = box27773_12_gram67_run96 :=
  run_from_eq row27773Orientation.signs 32 82 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a02173a871546372a352a15275328132a2818271a72176217521732163216150a265b26471546472a15261526052753281327032a281827142517521732152103210 box27773_12_gram67_run0_eq (run_from_eq row27773Orientation.signs 32 50 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a021 box27773_12_gram67_run32_eq (run_from_eq row27773Orientation.signs 32 18 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042 box27773_12_gram67_run64_eq (box27773_12_gram67_run96_eq)))

def box27773_12_gram67 : Tree 12 := .close 114 0x724142314321213043a832a871a8a4768476427686a5a365a265a16571547563526361a263828672637276328532813282a1a781a2818271a721a6218521842173216321a450615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5715461a2a15276327532813282a1a2818271a721a621a3217321a02173a871546372a352a15275328132a2818271a72176217521732163216150a265b26471546472a15261526052753281327032a281827142517521732152103210
private theorem box27773_12_gram67_checked : box27773_12_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram67_run (by decide +kernel)

def box27773_12_gram65 : Tree 12 := .split 6 0xa2b6a621a2b6a62140515310 1 2 (34613354374777) box27773_12_gram66 box27773_12_gram67
private theorem box27773_12_gram65_checked : box27773_12_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram65_run box27773_12_gram65_left_eq box27773_12_gram65_right_eq box27773_12_gram66_checked box27773_12_gram67_checked

def box27773_12_gram63 : Tree 12 := .split 12 0x7621a265b2646152a281a671827142517621612052103210 0 5 (130742704493633) box27773_12_gram64 box27773_12_gram65
private theorem box27773_12_gram63_checked : box27773_12_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram63_run box27773_12_gram63_left_eq box27773_12_gram63_right_eq box27773_12_gram64_checked box27773_12_gram65_checked

private def box27773_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram62_right.bind (run row27773Orientation.signs 3 0xa28182713210))).map Grid.toRows)
private def box27773_12_gram68_run0 : Option (Grid 12) := box27773_12_gram68_run0Rows.map Grid.ofRows
private theorem box27773_12_gram68_run0_eq : (box27773_12_gram62_right.bind (run row27773Orientation.signs 3 0xa28182713210)) = box27773_12_gram68_run0 := by decide +kernel

private theorem box27773_12_gram68_run : box27773_12_gram62_right.bind (run row27773Orientation.signs 3 0xa28182713210) = box27773_12_gram68_run0 :=
  box27773_12_gram68_run0_eq

private def box27773_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram68_run0 0 0 0 5 (130742704493633) false).map Grid.toRows)
private def box27773_12_gram68_left : Option (Grid 12) := box27773_12_gram68_leftRows.map Grid.ofRows
private theorem box27773_12_gram68_left_eq : splitChild? row27773Orientation.signs box27773_12_gram68_run0 0 0 0 5 (130742704493633) false = box27773_12_gram68_left := by decide +kernel

private def box27773_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram68_run0 0 0 0 5 (130742704493633) true).map Grid.toRows)
private def box27773_12_gram68_right : Option (Grid 12) := box27773_12_gram68_rightRows.map Grid.ofRows
private theorem box27773_12_gram68_right_eq : splitChild? row27773Orientation.signs box27773_12_gram68_run0 0 0 0 5 (130742704493633) true = box27773_12_gram68_right := by decide +kernel

private def box27773_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram68_left.bind (run row27773Orientation.signs 12 0xa265a621a265a69543506150954090536052405153105210))).map Grid.toRows)
private def box27773_12_gram69_run0 : Option (Grid 12) := box27773_12_gram69_run0Rows.map Grid.ofRows
private theorem box27773_12_gram69_run0_eq : (box27773_12_gram68_left.bind (run row27773Orientation.signs 12 0xa265a621a265a69543506150954090536052405153105210)) = box27773_12_gram69_run0 := by decide +kernel

private theorem box27773_12_gram69_run : box27773_12_gram68_left.bind (run row27773Orientation.signs 12 0xa265a621a265a69543506150954090536052405153105210) = box27773_12_gram69_run0 :=
  box27773_12_gram69_run0_eq

private def box27773_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram69_run0 0 0 1 2 (50663740155416) false).map Grid.toRows)
private def box27773_12_gram69_left : Option (Grid 12) := box27773_12_gram69_leftRows.map Grid.ofRows
private theorem box27773_12_gram69_left_eq : splitChild? row27773Orientation.signs box27773_12_gram69_run0 0 0 1 2 (50663740155416) false = box27773_12_gram69_left := by decide +kernel

private def box27773_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram69_run0 0 0 1 2 (50663740155416) true).map Grid.toRows)
private def box27773_12_gram69_right : Option (Grid 12) := box27773_12_gram69_rightRows.map Grid.ofRows
private theorem box27773_12_gram69_right_eq : splitChild? row27773Orientation.signs box27773_12_gram69_run0 0 0 1 2 (50663740155416) true = box27773_12_gram69_right := by decide +kernel

private def box27773_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram69_left.bind (run row27773Orientation.signs 22 0x2174715442737543437275327132732173a8a352a2818271a721a2657154a1527532a6217521521042103210))).map Grid.toRows)
private def box27773_12_gram70_run0 : Option (Grid 12) := box27773_12_gram70_run0Rows.map Grid.ofRows
private theorem box27773_12_gram70_run0_eq : (box27773_12_gram69_left.bind (run row27773Orientation.signs 22 0x2174715442737543437275327132732173a8a352a2818271a721a2657154a1527532a6217521521042103210)) = box27773_12_gram70_run0 := by decide +kernel

private theorem box27773_12_gram70_run : box27773_12_gram69_left.bind (run row27773Orientation.signs 22 0x2174715442737543437275327132732173a8a352a2818271a721a2657154a1527532a6217521521042103210) = box27773_12_gram70_run0 :=
  box27773_12_gram70_run0_eq

def box27773_12_gram70 : Tree 12 := .close 22 0x2174715442737543437275327132732173a8a352a2818271a721a2657154a1527532a6217521521042103210
private theorem box27773_12_gram70_checked : box27773_12_gram70.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram70_run (by decide +kernel)

private def box27773_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram69_right.bind (run row27773Orientation.signs 23 0x714343727132732173a87154a3527532a2818271a721a3217321a2657154a1527532a2814251a621732152103210))).map Grid.toRows)
private def box27773_12_gram71_run0 : Option (Grid 12) := box27773_12_gram71_run0Rows.map Grid.ofRows
private theorem box27773_12_gram71_run0_eq : (box27773_12_gram69_right.bind (run row27773Orientation.signs 23 0x714343727132732173a87154a3527532a2818271a721a3217321a2657154a1527532a2814251a621732152103210)) = box27773_12_gram71_run0 := by decide +kernel

private theorem box27773_12_gram71_run : box27773_12_gram69_right.bind (run row27773Orientation.signs 23 0x714343727132732173a87154a3527532a2818271a721a3217321a2657154a1527532a2814251a621732152103210) = box27773_12_gram71_run0 :=
  box27773_12_gram71_run0_eq

def box27773_12_gram71 : Tree 12 := .close 23 0x714343727132732173a87154a3527532a2818271a721a3217321a2657154a1527532a2814251a621732152103210
private theorem box27773_12_gram71_checked : box27773_12_gram71.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram71_run (by decide +kernel)

def box27773_12_gram69 : Tree 12 := .split 12 0xa265a621a265a69543506150954090536052405153105210 1 2 (50663740155416) box27773_12_gram70 box27773_12_gram71
private theorem box27773_12_gram69_checked : box27773_12_gram69.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram69_run box27773_12_gram69_left_eq box27773_12_gram69_right_eq box27773_12_gram70_checked box27773_12_gram71_checked

private def box27773_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram68_right.bind (run row27773Orientation.signs 9 0x73a8a721a321a265a621a265615253105210))).map Grid.toRows)
private def box27773_12_gram72_run0 : Option (Grid 12) := box27773_12_gram72_run0Rows.map Grid.ofRows
private theorem box27773_12_gram72_run0_eq : (box27773_12_gram68_right.bind (run row27773Orientation.signs 9 0x73a8a721a321a265a621a265615253105210)) = box27773_12_gram72_run0 := by decide +kernel

private theorem box27773_12_gram72_run : box27773_12_gram68_right.bind (run row27773Orientation.signs 9 0x73a8a721a321a265a621a265615253105210) = box27773_12_gram72_run0 :=
  box27773_12_gram72_run0_eq

private def box27773_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram72_run0 0 0 1 2 (50663740155416) false).map Grid.toRows)
private def box27773_12_gram72_left : Option (Grid 12) := box27773_12_gram72_leftRows.map Grid.ofRows
private theorem box27773_12_gram72_left_eq : splitChild? row27773Orientation.signs box27773_12_gram72_run0 0 0 1 2 (50663740155416) false = box27773_12_gram72_left := by decide +kernel

private def box27773_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram72_run0 0 0 1 2 (50663740155416) true).map Grid.toRows)
private def box27773_12_gram72_right : Option (Grid 12) := box27773_12_gram72_rightRows.map Grid.ofRows
private theorem box27773_12_gram72_right_eq : splitChild? row27773Orientation.signs box27773_12_gram72_run0 0 0 1 2 (50663740155416) true = box27773_12_gram72_right := by decide +kernel

private def box27773_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram72_left.bind (run row27773Orientation.signs 17 0xa182a152813282a1a2818271a2657154a1527532813282a1a2818271732152103210))).map Grid.toRows)
private def box27773_12_gram73_run0 : Option (Grid 12) := box27773_12_gram73_run0Rows.map Grid.ofRows
private theorem box27773_12_gram73_run0_eq : (box27773_12_gram72_left.bind (run row27773Orientation.signs 17 0xa182a152813282a1a2818271a2657154a1527532813282a1a2818271732152103210)) = box27773_12_gram73_run0 := by decide +kernel

private theorem box27773_12_gram73_run : box27773_12_gram72_left.bind (run row27773Orientation.signs 17 0xa182a152813282a1a2818271a2657154a1527532813282a1a2818271732152103210) = box27773_12_gram73_run0 :=
  box27773_12_gram73_run0_eq

def box27773_12_gram73 : Tree 12 := .close 17 0xa182a152813282a1a2818271a2657154a1527532813282a1a2818271732152103210
private theorem box27773_12_gram73_checked : box27773_12_gram73.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram73_run (by decide +kernel)

private def box27773_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram72_right.bind (run row27773Orientation.signs 26 0xa182a162a152813282a1a2818271715481a2a1527532813282a1a281827173a8a26571546152753282a1a721a321732152103210))).map Grid.toRows)
private def box27773_12_gram74_run0 : Option (Grid 12) := box27773_12_gram74_run0Rows.map Grid.ofRows
private theorem box27773_12_gram74_run0_eq : (box27773_12_gram72_right.bind (run row27773Orientation.signs 26 0xa182a162a152813282a1a2818271715481a2a1527532813282a1a281827173a8a26571546152753282a1a721a321732152103210)) = box27773_12_gram74_run0 := by decide +kernel

private theorem box27773_12_gram74_run : box27773_12_gram72_right.bind (run row27773Orientation.signs 26 0xa182a162a152813282a1a2818271715481a2a1527532813282a1a281827173a8a26571546152753282a1a721a321732152103210) = box27773_12_gram74_run0 :=
  box27773_12_gram74_run0_eq

def box27773_12_gram74 : Tree 12 := .close 26 0xa182a162a152813282a1a2818271715481a2a1527532813282a1a281827173a8a26571546152753282a1a721a321732152103210
private theorem box27773_12_gram74_checked : box27773_12_gram74.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram74_run (by decide +kernel)

def box27773_12_gram72 : Tree 12 := .split 9 0x73a8a721a321a265a621a265615253105210 1 2 (50663740155416) box27773_12_gram73 box27773_12_gram74
private theorem box27773_12_gram72_checked : box27773_12_gram72.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram72_run box27773_12_gram72_left_eq box27773_12_gram72_right_eq box27773_12_gram73_checked box27773_12_gram74_checked

def box27773_12_gram68 : Tree 12 := .split 3 0xa28182713210 0 5 (130742704493633) box27773_12_gram69 box27773_12_gram72
private theorem box27773_12_gram68_checked : box27773_12_gram68.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram68_run box27773_12_gram68_left_eq box27773_12_gram68_right_eq box27773_12_gram69_checked box27773_12_gram72_checked

def box27773_12_gram62 : Tree 12 := .split 1 0x7642 1 2 (42638547265097) box27773_12_gram63 box27773_12_gram68
private theorem box27773_12_gram62_checked : box27773_12_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram62_run box27773_12_gram62_left_eq box27773_12_gram62_right_eq box27773_12_gram63_checked box27773_12_gram68_checked

private def box27773_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram61_right.bind (run row27773Orientation.signs 32 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_12_gram75_run0 : Option (Grid 12) := box27773_12_gram75_run0Rows.map Grid.ofRows
private theorem box27773_12_gram75_run0_eq : (box27773_12_gram61_right.bind (run row27773Orientation.signs 32 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310)) = box27773_12_gram75_run0 := by decide +kernel

private def box27773_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram75_run0.bind (run row27773Orientation.signs 32 0x5431539043909540905350439051405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341))).map Grid.toRows)
private def box27773_12_gram75_run32 : Option (Grid 12) := box27773_12_gram75_run32Rows.map Grid.ofRows
private theorem box27773_12_gram75_run32_eq : (box27773_12_gram75_run0.bind (run row27773Orientation.signs 32 0x5431539043909540905350439051405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341)) = box27773_12_gram75_run32 := by decide +kernel

private def box27773_12_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram75_run32.bind (run row27773Orientation.signs 2 0x54315390))).map Grid.toRows)
private def box27773_12_gram75_run64 : Option (Grid 12) := box27773_12_gram75_run64Rows.map Grid.ofRows
private theorem box27773_12_gram75_run64_eq : (box27773_12_gram75_run32.bind (run row27773Orientation.signs 2 0x54315390)) = box27773_12_gram75_run64 := by decide +kernel

private theorem box27773_12_gram75_run : box27773_12_gram61_right.bind (run row27773Orientation.signs 66 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310) = box27773_12_gram75_run64 :=
  run_from_eq row27773Orientation.signs 32 34 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310 box27773_12_gram75_run0_eq (run_from_eq row27773Orientation.signs 32 2 0x5431539043909540905350439051405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341 box27773_12_gram75_run32_eq (box27773_12_gram75_run64_eq))

def box27773_12_gram75 : Tree 12 := .close 66 0x543153904390954090535043905140515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490434031439090434390431090534051435095405310
private theorem box27773_12_gram75_checked : box27773_12_gram75.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram75_run (by decide +kernel)

def box27773_12_gram61 : Tree 12 := .split 0 0x0 0 5 (141863825270063) box27773_12_gram62 box27773_12_gram75
theorem box27773_12_gram61_checked : box27773_12_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram61_run box27773_12_gram61_left_eq box27773_12_gram61_right_eq box27773_12_gram62_checked box27773_12_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
