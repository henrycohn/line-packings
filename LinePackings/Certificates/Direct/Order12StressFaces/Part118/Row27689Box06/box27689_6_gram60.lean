module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

/-! # Gram checks for row 27689 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_6_gram60_run : box27689_6_gram4_right.bind (run row27689Orientation.signs 0 0x0) = box27689_6_gram4_right :=
  run_from_zero row27689Orientation.signs 0 box27689_6_gram4_right

private def box27689_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram4_right 0 0 1 7 (-66641564686245) false).map Grid.toRows)
private def box27689_6_gram60_left : Option (Grid 12) := box27689_6_gram60_leftRows.map Grid.ofRows
private theorem box27689_6_gram60_left_eq : splitChild? row27689Orientation.signs box27689_6_gram4_right 0 0 1 7 (-66641564686245) false = box27689_6_gram60_left := by decide +kernel

private def box27689_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram4_right 0 0 1 7 (-66641564686245) true).map Grid.toRows)
private def box27689_6_gram60_right : Option (Grid 12) := box27689_6_gram60_rightRows.map Grid.ofRows
private theorem box27689_6_gram60_right_eq : splitChild? row27689Orientation.signs box27689_6_gram4_right 0 0 1 7 (-66641564686245) true = box27689_6_gram60_right := by decide +kernel

private def box27689_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram60_left.bind (run row27689Orientation.signs 32 0xa05353a2a352a0323271a05152315031a32121303210a387a28771a5a17552a382738253a13252317321532150212130321075a885a752a32173738132717531))).map Grid.toRows)
private def box27689_6_gram61_run0 : Option (Grid 12) := box27689_6_gram61_run0Rows.map Grid.ofRows
private theorem box27689_6_gram61_run0_eq : (box27689_6_gram60_left.bind (run row27689Orientation.signs 32 0xa05353a2a352a0323271a05152315031a32121303210a387a28771a5a17552a382738253a13252317321532150212130321075a885a752a32173738132717531)) = box27689_6_gram61_run0 := by decide +kernel

private theorem box27689_6_gram61_run : box27689_6_gram60_left.bind (run row27689Orientation.signs 32 0xa05353a2a352a0323271a05152315031a32121303210a387a28771a5a17552a382738253a13252317321532150212130321075a885a752a32173738132717531) = box27689_6_gram61_run0 :=
  box27689_6_gram61_run0_eq

def box27689_6_gram61 : Tree 12 := .close 32 0xa05353a2a352a0323271a05152315031a32121303210a387a28771a5a17552a382738253a13252317321532150212130321075a885a752a32173738132717531
private theorem box27689_6_gram61_checked : box27689_6_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram61_run (by decide +kernel)

private theorem box27689_6_gram62_run : box27689_6_gram60_right.bind (run row27689Orientation.signs 0 0x0) = box27689_6_gram60_right :=
  run_from_zero row27689Orientation.signs 0 box27689_6_gram60_right

private def box27689_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram60_right 0 0 3 7 (160910657686000) false).map Grid.toRows)
private def box27689_6_gram62_left : Option (Grid 12) := box27689_6_gram62_leftRows.map Grid.ofRows
private theorem box27689_6_gram62_left_eq : splitChild? row27689Orientation.signs box27689_6_gram60_right 0 0 3 7 (160910657686000) false = box27689_6_gram62_left := by decide +kernel

private def box27689_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram60_right 0 0 3 7 (160910657686000) true).map Grid.toRows)
private def box27689_6_gram62_right : Option (Grid 12) := box27689_6_gram62_rightRows.map Grid.ofRows
private theorem box27689_6_gram62_right_eq : splitChild? row27689Orientation.signs box27689_6_gram60_right 0 0 3 7 (160910657686000) true = box27689_6_gram62_right := by decide +kernel

private def box27689_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram62_left.bind (run row27689Orientation.signs 2 0xa3878073))).map Grid.toRows)
private def box27689_6_gram63_run0 : Option (Grid 12) := box27689_6_gram63_run0Rows.map Grid.ofRows
private theorem box27689_6_gram63_run0_eq : (box27689_6_gram62_left.bind (run row27689Orientation.signs 2 0xa3878073)) = box27689_6_gram63_run0 := by decide +kernel

private theorem box27689_6_gram63_run : box27689_6_gram62_left.bind (run row27689Orientation.signs 2 0xa3878073) = box27689_6_gram63_run0 :=
  box27689_6_gram63_run0_eq

private def box27689_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram63_run0 0 0 1 7 (-43352836386112) false).map Grid.toRows)
private def box27689_6_gram63_left : Option (Grid 12) := box27689_6_gram63_leftRows.map Grid.ofRows
private theorem box27689_6_gram63_left_eq : splitChild? row27689Orientation.signs box27689_6_gram63_run0 0 0 1 7 (-43352836386112) false = box27689_6_gram63_left := by decide +kernel

private def box27689_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram63_run0 0 0 1 7 (-43352836386112) true).map Grid.toRows)
private def box27689_6_gram63_right : Option (Grid 12) := box27689_6_gram63_rightRows.map Grid.ofRows
private theorem box27689_6_gram63_right_eq : splitChild? row27689Orientation.signs box27689_6_gram63_run0 0 0 1 7 (-43352836386112) true = box27689_6_gram63_right := by decide +kernel

private def box27689_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram63_left.bind (run row27689Orientation.signs 10 0x758385a775a37521213052a33210213032717531))).map Grid.toRows)
private def box27689_6_gram64_run0 : Option (Grid 12) := box27689_6_gram64_run0Rows.map Grid.ofRows
private theorem box27689_6_gram64_run0_eq : (box27689_6_gram63_left.bind (run row27689Orientation.signs 10 0x758385a775a37521213052a33210213032717531)) = box27689_6_gram64_run0 := by decide +kernel

private theorem box27689_6_gram64_run : box27689_6_gram63_left.bind (run row27689Orientation.signs 10 0x758385a775a37521213052a33210213032717531) = box27689_6_gram64_run0 :=
  box27689_6_gram64_run0_eq

def box27689_6_gram64 : Tree 12 := .close 10 0x758385a775a37521213052a33210213032717531
private theorem box27689_6_gram64_checked : box27689_6_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram64_run (by decide +kernel)

private def box27689_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram63_right.bind (run row27689Orientation.signs 26 0x8271218082712180827121808273954132a0a0839143804354a1a471a051a17575a3504375a154a1a187a974a174817443719731))).map Grid.toRows)
private def box27689_6_gram65_run0 : Option (Grid 12) := box27689_6_gram65_run0Rows.map Grid.ofRows
private theorem box27689_6_gram65_run0_eq : (box27689_6_gram63_right.bind (run row27689Orientation.signs 26 0x8271218082712180827121808273954132a0a0839143804354a1a471a051a17575a3504375a154a1a187a974a174817443719731)) = box27689_6_gram65_run0 := by decide +kernel

private theorem box27689_6_gram65_run : box27689_6_gram63_right.bind (run row27689Orientation.signs 26 0x8271218082712180827121808273954132a0a0839143804354a1a471a051a17575a3504375a154a1a187a974a174817443719731) = box27689_6_gram65_run0 :=
  box27689_6_gram65_run0_eq

private def box27689_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram65_run0 0 0 3 7 (138179019285479) false).map Grid.toRows)
private def box27689_6_gram65_left : Option (Grid 12) := box27689_6_gram65_leftRows.map Grid.ofRows
private theorem box27689_6_gram65_left_eq : splitChild? row27689Orientation.signs box27689_6_gram65_run0 0 0 3 7 (138179019285479) false = box27689_6_gram65_left := by decide +kernel

private def box27689_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram65_run0 0 0 3 7 (138179019285479) true).map Grid.toRows)
private def box27689_6_gram65_right : Option (Grid 12) := box27689_6_gram65_rightRows.map Grid.ofRows
private theorem box27689_6_gram65_right_eq : splitChild? row27689Orientation.signs box27689_6_gram65_run0 0 0 3 7 (138179019285479) true = box27689_6_gram65_right := by decide +kernel

private def box27689_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram65_left.bind (run row27689Orientation.signs 32 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597b19797a395a375a3b19380734351a05170515341a940b375a17575a354a350a3a973a043a0829571a4718271a0512180a387a187a08781738073827170312180))).map Grid.toRows)
private def box27689_6_gram66_run0 : Option (Grid 12) := box27689_6_gram66_run0Rows.map Grid.ofRows
private theorem box27689_6_gram66_run0_eq : (box27689_6_gram65_left.bind (run row27689Orientation.signs 32 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597b19797a395a375a3b19380734351a05170515341a940b375a17575a354a350a3a973a043a0829571a4718271a0512180a387a187a08781738073827170312180)) = box27689_6_gram66_run0 := by decide +kernel

private def box27689_6_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram66_run0.bind (run row27689Orientation.signs 22 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597))).map Grid.toRows)
private def box27689_6_gram66_run32 : Option (Grid 12) := box27689_6_gram66_run32Rows.map Grid.ofRows
private theorem box27689_6_gram66_run32_eq : (box27689_6_gram66_run0.bind (run row27689Orientation.signs 22 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597)) = box27689_6_gram66_run32 := by decide +kernel

private theorem box27689_6_gram66_run : box27689_6_gram65_left.bind (run row27689Orientation.signs 54 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597b19797a395a375a3b19380734351a05170515341a940b375a17575a354a350a3a973a043a0829571a4718271a0512180a387a187a08781738073827170312180) = box27689_6_gram66_run32 :=
  run_from_eq row27689Orientation.signs 32 22 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597b19797a395a375a3b19380734351a05170515341a940b375a17575a354a350a3a973a043a0829571a4718271a0512180a387a187a08781738073827170312180 box27689_6_gram66_run0_eq (box27689_6_gram66_run32_eq)

def box27689_6_gram66 : Tree 12 := .close 54 0x85b995b7b5767621617597a395a376b26152a940984052b6b27652a3857376b2b271403132a0218085a7b597b19797a395a375a3b19380734351a05170515341a940b375a17575a354a350a3a973a043a0829571a4718271a0512180a387a187a08781738073827170312180
private theorem box27689_6_gram66_checked : box27689_6_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram65_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram66_run (by decide +kernel)

private def box27689_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram65_right.bind (run row27689Orientation.signs 18 0x845085a784a754a37583a45385438043504353415431403185a7a38775a354a343717531))).map Grid.toRows)
private def box27689_6_gram67_run0 : Option (Grid 12) := box27689_6_gram67_run0Rows.map Grid.ofRows
private theorem box27689_6_gram67_run0_eq : (box27689_6_gram65_right.bind (run row27689Orientation.signs 18 0x845085a784a754a37583a45385438043504353415431403185a7a38775a354a343717531)) = box27689_6_gram67_run0 := by decide +kernel

private theorem box27689_6_gram67_run : box27689_6_gram65_right.bind (run row27689Orientation.signs 18 0x845085a784a754a37583a45385438043504353415431403185a7a38775a354a343717531) = box27689_6_gram67_run0 :=
  box27689_6_gram67_run0_eq

def box27689_6_gram67 : Tree 12 := .close 18 0x845085a784a754a37583a45385438043504353415431403185a7a38775a354a343717531
private theorem box27689_6_gram67_checked : box27689_6_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram67_run (by decide +kernel)

def box27689_6_gram65 : Tree 12 := .split 26 0x8271218082712180827121808273954132a0a0839143804354a1a471a051a17575a3504375a154a1a187a974a174817443719731 3 7 (138179019285479) box27689_6_gram66 box27689_6_gram67
private theorem box27689_6_gram65_checked : box27689_6_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram65_run box27689_6_gram65_left_eq box27689_6_gram65_right_eq box27689_6_gram66_checked box27689_6_gram67_checked

def box27689_6_gram63 : Tree 12 := .split 2 0xa3878073 1 7 (-43352836386112) box27689_6_gram64 box27689_6_gram65
private theorem box27689_6_gram63_checked : box27689_6_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram62_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram63_run box27689_6_gram63_left_eq box27689_6_gram63_right_eq box27689_6_gram64_checked box27689_6_gram65_checked

private def box27689_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram62_right.bind (run row27689Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27689_6_gram68_run0 : Option (Grid 12) := box27689_6_gram68_run0Rows.map Grid.ofRows
private theorem box27689_6_gram68_run0_eq : (box27689_6_gram62_right.bind (run row27689Orientation.signs 1 0x7043)) = box27689_6_gram68_run0 := by decide +kernel

private theorem box27689_6_gram68_run : box27689_6_gram62_right.bind (run row27689Orientation.signs 1 0x7043) = box27689_6_gram68_run0 :=
  box27689_6_gram68_run0_eq

def box27689_6_gram68 : Tree 12 := .close 1 0x7043
private theorem box27689_6_gram68_checked : box27689_6_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram68_run (by decide +kernel)

def box27689_6_gram62 : Tree 12 := .split 0 0x0 3 7 (160910657686000) box27689_6_gram63 box27689_6_gram68
private theorem box27689_6_gram62_checked : box27689_6_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram62_run box27689_6_gram62_left_eq box27689_6_gram62_right_eq box27689_6_gram63_checked box27689_6_gram68_checked

def box27689_6_gram60 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27689_6_gram61 box27689_6_gram62
theorem box27689_6_gram60_checked : box27689_6_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram60_run box27689_6_gram60_left_eq box27689_6_gram60_right_eq box27689_6_gram61_checked box27689_6_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
