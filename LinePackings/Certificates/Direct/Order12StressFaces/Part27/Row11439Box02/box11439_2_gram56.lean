module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds

/-! # Gram checks for row 11439 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052))).map Grid.toRows)
private def box11439_2_gram56_run0 : Option (Grid 12) := box11439_2_gram56_run0Rows.map Grid.ofRows
private theorem box11439_2_gram56_run0_eq : (box11439_2_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052)) = box11439_2_gram56_run0 := by decide +kernel

private theorem box11439_2_gram56_run : box11439_2_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052) = box11439_2_gram56_run0 :=
  box11439_2_gram56_run0_eq

private def box11439_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram56_run0 0 0 3 10 (-110324860391599) false).map Grid.toRows)
private def box11439_2_gram56_left : Option (Grid 12) := box11439_2_gram56_leftRows.map Grid.ofRows
private theorem box11439_2_gram56_left_eq : splitChild? row11439Orientation.signs box11439_2_gram56_run0 0 0 3 10 (-110324860391599) false = box11439_2_gram56_left := by decide +kernel

private def box11439_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram56_run0 0 0 3 10 (-110324860391599) true).map Grid.toRows)
private def box11439_2_gram56_right : Option (Grid 12) := box11439_2_gram56_rightRows.map Grid.ofRows
private theorem box11439_2_gram56_right_eq : splitChild? row11439Orientation.signs box11439_2_gram56_run0 0 0 3 10 (-110324860391599) true = box11439_2_gram56_right := by decide +kernel

private theorem box11439_2_gram57_run : box11439_2_gram56_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram56_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram56_left

private def box11439_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram56_left 0 0 3 5 (-77352350842874) false).map Grid.toRows)
private def box11439_2_gram57_left : Option (Grid 12) := box11439_2_gram57_leftRows.map Grid.ofRows
private theorem box11439_2_gram57_left_eq : splitChild? row11439Orientation.signs box11439_2_gram56_left 0 0 3 5 (-77352350842874) false = box11439_2_gram57_left := by decide +kernel

private def box11439_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram56_left 0 0 3 5 (-77352350842874) true).map Grid.toRows)
private def box11439_2_gram57_right : Option (Grid 12) := box11439_2_gram57_rightRows.map Grid.ofRows
private theorem box11439_2_gram57_right_eq : splitChild? row11439Orientation.signs box11439_2_gram56_left 0 0 3 5 (-77352350842874) true = box11439_2_gram57_right := by decide +kernel

private def box11439_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram57_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_2_gram58_run0 : Option (Grid 12) := box11439_2_gram58_run0Rows.map Grid.ofRows
private theorem box11439_2_gram58_run0_eq : (box11439_2_gram57_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_2_gram58_run0 := by decide +kernel

private theorem box11439_2_gram58_run : box11439_2_gram57_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_2_gram58_run0 :=
  box11439_2_gram58_run0_eq

def box11439_2_gram58 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_2_gram58_checked : box11439_2_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram57_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram58_run (by decide +kernel)

private theorem box11439_2_gram59_run : box11439_2_gram57_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram57_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram57_right

private def box11439_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram57_right 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box11439_2_gram59_left : Option (Grid 12) := box11439_2_gram59_leftRows.map Grid.ofRows
private theorem box11439_2_gram59_left_eq : splitChild? row11439Orientation.signs box11439_2_gram57_right 0 0 0 5 (157610525625455) false = box11439_2_gram59_left := by decide +kernel

private def box11439_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram57_right 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box11439_2_gram59_right : Option (Grid 12) := box11439_2_gram59_rightRows.map Grid.ofRows
private theorem box11439_2_gram59_right_eq : splitChild? row11439Orientation.signs box11439_2_gram57_right 0 0 0 5 (157610525625455) true = box11439_2_gram59_right := by decide +kernel

private theorem box11439_2_gram60_run : box11439_2_gram59_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram59_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram59_left

private def box11439_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram59_left 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box11439_2_gram60_left : Option (Grid 12) := box11439_2_gram60_leftRows.map Grid.ofRows
private theorem box11439_2_gram60_left_eq : splitChild? row11439Orientation.signs box11439_2_gram59_left 0 0 3 10 (-157610525625456) false = box11439_2_gram60_left := by decide +kernel

private def box11439_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram59_left 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box11439_2_gram60_right : Option (Grid 12) := box11439_2_gram60_rightRows.map Grid.ofRows
private theorem box11439_2_gram60_right_eq : splitChild? row11439Orientation.signs box11439_2_gram59_left 0 0 3 10 (-157610525625456) true = box11439_2_gram60_right := by decide +kernel

private def box11439_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram60_left.bind (run row11439Orientation.signs 2 0x87a3a753))).map Grid.toRows)
private def box11439_2_gram61_run0 : Option (Grid 12) := box11439_2_gram61_run0Rows.map Grid.ofRows
private theorem box11439_2_gram61_run0_eq : (box11439_2_gram60_left.bind (run row11439Orientation.signs 2 0x87a3a753)) = box11439_2_gram61_run0 := by decide +kernel

private theorem box11439_2_gram61_run : box11439_2_gram60_left.bind (run row11439Orientation.signs 2 0x87a3a753) = box11439_2_gram61_run0 :=
  box11439_2_gram61_run0_eq

private def box11439_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram61_run0 0 0 3 5 (-47142851582264) false).map Grid.toRows)
private def box11439_2_gram61_left : Option (Grid 12) := box11439_2_gram61_leftRows.map Grid.ofRows
private theorem box11439_2_gram61_left_eq : splitChild? row11439Orientation.signs box11439_2_gram61_run0 0 0 3 5 (-47142851582264) false = box11439_2_gram61_left := by decide +kernel

private def box11439_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram61_run0 0 0 3 5 (-47142851582264) true).map Grid.toRows)
private def box11439_2_gram61_right : Option (Grid 12) := box11439_2_gram61_rightRows.map Grid.ofRows
private theorem box11439_2_gram61_right_eq : splitChild? row11439Orientation.signs box11439_2_gram61_run0 0 0 3 5 (-47142851582264) true = box11439_2_gram61_right := by decide +kernel

private def box11439_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram61_left.bind (run row11439Orientation.signs 8 0xa38585a3853053a8853053a885a38530))).map Grid.toRows)
private def box11439_2_gram62_run0 : Option (Grid 12) := box11439_2_gram62_run0Rows.map Grid.ofRows
private theorem box11439_2_gram62_run0_eq : (box11439_2_gram61_left.bind (run row11439Orientation.signs 8 0xa38585a3853053a8853053a885a38530)) = box11439_2_gram62_run0 := by decide +kernel

private theorem box11439_2_gram62_run : box11439_2_gram61_left.bind (run row11439Orientation.signs 8 0xa38585a3853053a8853053a885a38530) = box11439_2_gram62_run0 :=
  box11439_2_gram62_run0_eq

def box11439_2_gram62 : Tree 12 := .close 8 0xa38585a3853053a8853053a885a38530
private theorem box11439_2_gram62_checked : box11439_2_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram62_run (by decide +kernel)

private def box11439_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram61_right.bind (run row11439Orientation.signs 32 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087a276a183708376a181306120a38587a385738073a753a38587a3a1838573a073705353a8a38587a3708385738170a37587a380738753705353a8a3758573a753))).map Grid.toRows)
private def box11439_2_gram63_run0 : Option (Grid 12) := box11439_2_gram63_run0Rows.map Grid.ofRows
private theorem box11439_2_gram63_run0_eq : (box11439_2_gram61_right.bind (run row11439Orientation.signs 32 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087a276a183708376a181306120a38587a385738073a753a38587a3a1838573a073705353a8a38587a3708385738170a37587a380738753705353a8a3758573a753)) = box11439_2_gram63_run0 := by decide +kernel

private def box11439_2_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram63_run0.bind (run row11439Orientation.signs 22 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087))).map Grid.toRows)
private def box11439_2_gram63_run32 : Option (Grid 12) := box11439_2_gram63_run32Rows.map Grid.ofRows
private theorem box11439_2_gram63_run32_eq : (box11439_2_gram63_run0.bind (run row11439Orientation.signs 22 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087)) = box11439_2_gram63_run32 := by decide +kernel

private theorem box11439_2_gram63_run : box11439_2_gram61_right.bind (run row11439Orientation.signs 54 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087a276a183708376a181306120a38587a385738073a753a38587a3a1838573a073705353a8a38587a3708385738170a37587a380738753705353a8a3758573a753) = box11439_2_gram63_run32 :=
  run_from_eq row11439Orientation.signs 32 22 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087a276a183708376a181306120a38587a385738073a753a38587a3a1838573a073705353a8a38587a3708385738170a37587a380738753705353a8a3758573a753 box11439_2_gram63_run0_eq (box11439_2_gram63_run32_eq)

private def box11439_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram63_run32 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box11439_2_gram63_left : Option (Grid 12) := box11439_2_gram63_leftRows.map Grid.ofRows
private theorem box11439_2_gram63_left_eq : splitChild? row11439Orientation.signs box11439_2_gram63_run32 0 0 0 5 (133967693008527) false = box11439_2_gram63_left := by decide +kernel

private def box11439_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram63_run32 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box11439_2_gram63_right : Option (Grid 12) := box11439_2_gram63_rightRows.map Grid.ofRows
private theorem box11439_2_gram63_right_eq : splitChild? row11439Orientation.signs box11439_2_gram63_run32 0 0 0 5 (133967693008527) true = box11439_2_gram63_right := by decide +kernel

private def box11439_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram63_left.bind (run row11439Orientation.signs 22 0x852082a68073867276a187a06170612070a860a882a680738672a05276a1a071867082502150513021306120))).map Grid.toRows)
private def box11439_2_gram64_run0 : Option (Grid 12) := box11439_2_gram64_run0Rows.map Grid.ofRows
private theorem box11439_2_gram64_run0_eq : (box11439_2_gram63_left.bind (run row11439Orientation.signs 22 0x852082a68073867276a187a06170612070a860a882a680738672a05276a1a071867082502150513021306120)) = box11439_2_gram64_run0 := by decide +kernel

private theorem box11439_2_gram64_run : box11439_2_gram63_left.bind (run row11439Orientation.signs 22 0x852082a68073867276a187a06170612070a860a882a680738672a05276a1a071867082502150513021306120) = box11439_2_gram64_run0 :=
  box11439_2_gram64_run0_eq

def box11439_2_gram64 : Tree 12 := .close 22 0x852082a68073867276a187a06170612070a860a882a680738672a05276a1a071867082502150513021306120
private theorem box11439_2_gram64_checked : box11439_2_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram64_run (by decide +kernel)

private def box11439_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram63_right.bind (run row11439Orientation.signs 4 0x1075708387a07053))).map Grid.toRows)
private def box11439_2_gram65_run0 : Option (Grid 12) := box11439_2_gram65_run0Rows.map Grid.ofRows
private theorem box11439_2_gram65_run0_eq : (box11439_2_gram63_right.bind (run row11439Orientation.signs 4 0x1075708387a07053)) = box11439_2_gram65_run0 := by decide +kernel

private theorem box11439_2_gram65_run : box11439_2_gram63_right.bind (run row11439Orientation.signs 4 0x1075708387a07053) = box11439_2_gram65_run0 :=
  box11439_2_gram65_run0_eq

def box11439_2_gram65 : Tree 12 := .close 4 0x1075708387a07053
private theorem box11439_2_gram65_checked : box11439_2_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram65_run (by decide +kernel)

def box11439_2_gram63 : Tree 12 := .split 54 0x87a3a18382718273a753875332708130213053a882a5a38570838573807387a07053a052a071327053a8a087a276a183708376a181306120a38587a385738073a753a38587a3a1838573a073705353a8a38587a3708385738170a37587a380738753705353a8a3758573a753 0 5 (133967693008527) box11439_2_gram64 box11439_2_gram65
private theorem box11439_2_gram63_checked : box11439_2_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram63_run box11439_2_gram63_left_eq box11439_2_gram63_right_eq box11439_2_gram64_checked box11439_2_gram65_checked

def box11439_2_gram61 : Tree 12 := .split 2 0x87a3a753 3 5 (-47142851582264) box11439_2_gram62 box11439_2_gram63
private theorem box11439_2_gram61_checked : box11439_2_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram61_run box11439_2_gram61_left_eq box11439_2_gram61_right_eq box11439_2_gram62_checked box11439_2_gram63_checked

private def box11439_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram60_right.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_2_gram66_run0 : Option (Grid 12) := box11439_2_gram66_run0Rows.map Grid.ofRows
private theorem box11439_2_gram66_run0_eq : (box11439_2_gram60_right.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_2_gram66_run0 := by decide +kernel

private theorem box11439_2_gram66_run : box11439_2_gram60_right.bind (run row11439Orientation.signs 1 0x85a3) = box11439_2_gram66_run0 :=
  box11439_2_gram66_run0_eq

private def box11439_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram66_run0 0 0 3 5 (-46552940383380) false).map Grid.toRows)
private def box11439_2_gram66_left : Option (Grid 12) := box11439_2_gram66_leftRows.map Grid.ofRows
private theorem box11439_2_gram66_left_eq : splitChild? row11439Orientation.signs box11439_2_gram66_run0 0 0 3 5 (-46552940383380) false = box11439_2_gram66_left := by decide +kernel

private def box11439_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram66_run0 0 0 3 5 (-46552940383380) true).map Grid.toRows)
private def box11439_2_gram66_right : Option (Grid 12) := box11439_2_gram66_rightRows.map Grid.ofRows
private theorem box11439_2_gram66_right_eq : splitChild? row11439Orientation.signs box11439_2_gram66_run0 0 0 3 5 (-46552940383380) true = box11439_2_gram66_right := by decide +kernel

private def box11439_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram66_left.bind (run row11439Orientation.signs 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310a04340a1a043a052a271a2414031425021304310a183403132708170873043107083a073807387534031431085a37083a7538753425370534053403143508530))).map Grid.toRows)
private def box11439_2_gram67_run0 : Option (Grid 12) := box11439_2_gram67_run0Rows.map Grid.ofRows
private theorem box11439_2_gram67_run0_eq : (box11439_2_gram66_left.bind (run row11439Orientation.signs 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310a04340a1a043a052a271a2414031425021304310a183403132708170873043107083a073807387534031431085a37083a7538753425370534053403143508530)) = box11439_2_gram67_run0 := by decide +kernel

private def box11439_2_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram67_run0.bind (run row11439Orientation.signs 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310))).map Grid.toRows)
private def box11439_2_gram67_run32 : Option (Grid 12) := box11439_2_gram67_run32Rows.map Grid.ofRows
private theorem box11439_2_gram67_run32_eq : (box11439_2_gram67_run0.bind (run row11439Orientation.signs 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310)) = box11439_2_gram67_run32 := by decide +kernel

private def box11439_2_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram67_run32.bind (run row11439Orientation.signs 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a1))).map Grid.toRows)
private def box11439_2_gram67_run64 : Option (Grid 12) := box11439_2_gram67_run64Rows.map Grid.ofRows
private theorem box11439_2_gram67_run64_eq : (box11439_2_gram67_run32.bind (run row11439Orientation.signs 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a1)) = box11439_2_gram67_run64 := by decide +kernel

private theorem box11439_2_gram67_run : box11439_2_gram66_left.bind (run row11439Orientation.signs 96 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310a04340a1a043a052a271a2414031425021304310a183403132708170873043107083a073807387534031431085a37083a7538753425370534053403143508530) = box11439_2_gram67_run64 :=
  run_from_eq row11439Orientation.signs 32 64 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310a04340a1a043a052a271a2414031425021304310a183403132708170873043107083a073807387534031431085a37083a7538753425370534053403143508530 box11439_2_gram67_run0_eq (run_from_eq row11439Orientation.signs 32 32 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310 box11439_2_gram67_run32_eq (box11439_2_gram67_run64_eq))

private def box11439_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram67_run64 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box11439_2_gram67_left : Option (Grid 12) := box11439_2_gram67_leftRows.map Grid.ofRows
private theorem box11439_2_gram67_left_eq : splitChild? row11439Orientation.signs box11439_2_gram67_run64 0 0 3 10 (-133967693008528) false = box11439_2_gram67_left := by decide +kernel

private def box11439_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram67_run64 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box11439_2_gram67_right : Option (Grid 12) := box11439_2_gram67_rightRows.map Grid.ofRows
private theorem box11439_2_gram67_right_eq : splitChild? row11439Orientation.signs box11439_2_gram67_run64 0 0 3 10 (-133967693008528) true = box11439_2_gram67_right := by decide +kernel

private def box11439_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram67_left.bind (run row11439Orientation.signs 24 0xa421a130213042103210a47521a4a183a753a253a043a152a05240527432513240a1a241425032402140213043204210))).map Grid.toRows)
private def box11439_2_gram68_run0 : Option (Grid 12) := box11439_2_gram68_run0Rows.map Grid.ofRows
private theorem box11439_2_gram68_run0_eq : (box11439_2_gram67_left.bind (run row11439Orientation.signs 24 0xa421a130213042103210a47521a4a183a753a253a043a152a05240527432513240a1a241425032402140213043204210)) = box11439_2_gram68_run0 := by decide +kernel

private theorem box11439_2_gram68_run : box11439_2_gram67_left.bind (run row11439Orientation.signs 24 0xa421a130213042103210a47521a4a183a753a253a043a152a05240527432513240a1a241425032402140213043204210) = box11439_2_gram68_run0 :=
  box11439_2_gram68_run0_eq

def box11439_2_gram68 : Tree 12 := .close 24 0xa421a130213042103210a47521a4a183a753a253a043a152a05240527432513240a1a241425032402140213043204210
private theorem box11439_2_gram68_checked : box11439_2_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram68_run (by decide +kernel)

private def box11439_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram67_right.bind (run row11439Orientation.signs 2 0xa4304320))).map Grid.toRows)
private def box11439_2_gram69_run0 : Option (Grid 12) := box11439_2_gram69_run0Rows.map Grid.ofRows
private theorem box11439_2_gram69_run0_eq : (box11439_2_gram67_right.bind (run row11439Orientation.signs 2 0xa4304320)) = box11439_2_gram69_run0 := by decide +kernel

private theorem box11439_2_gram69_run : box11439_2_gram67_right.bind (run row11439Orientation.signs 2 0xa4304320) = box11439_2_gram69_run0 :=
  box11439_2_gram69_run0_eq

def box11439_2_gram69 : Tree 12 := .close 2 0xa4304320
private theorem box11439_2_gram69_checked : box11439_2_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram69_run (by decide +kernel)

def box11439_2_gram67 : Tree 12 := .split 96 0xa18342538172a05240a132402130432082a572a532a5a183a2534253a0438172a05240a1a241425032402130a710431082a532a5a183a243a0438172a05240a14250a2403240823021304310a043a05240a14250a2403240431082a5a243a043a05240a14250a24032404310a04340a14310a043a05240a1a271a78042504310a04340a1a043a052a271a2414031425021304310a183403132708170873043107083a073807387534031431085a37083a7538753425370534053403143508530 3 10 (-133967693008528) box11439_2_gram68 box11439_2_gram69
private theorem box11439_2_gram67_checked : box11439_2_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram67_run box11439_2_gram67_left_eq box11439_2_gram67_right_eq box11439_2_gram68_checked box11439_2_gram69_checked

private def box11439_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram66_right.bind (run row11439Orientation.signs 2 0x87537053))).map Grid.toRows)
private def box11439_2_gram70_run0 : Option (Grid 12) := box11439_2_gram70_run0Rows.map Grid.ofRows
private theorem box11439_2_gram70_run0_eq : (box11439_2_gram66_right.bind (run row11439Orientation.signs 2 0x87537053)) = box11439_2_gram70_run0 := by decide +kernel

private theorem box11439_2_gram70_run : box11439_2_gram66_right.bind (run row11439Orientation.signs 2 0x87537053) = box11439_2_gram70_run0 :=
  box11439_2_gram70_run0_eq

private def box11439_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram70_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box11439_2_gram70_left : Option (Grid 12) := box11439_2_gram70_leftRows.map Grid.ofRows
private theorem box11439_2_gram70_left_eq : splitChild? row11439Orientation.signs box11439_2_gram70_run0 0 0 3 10 (-133967693008528) false = box11439_2_gram70_left := by decide +kernel

private def box11439_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram70_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box11439_2_gram70_right : Option (Grid 12) := box11439_2_gram70_rightRows.map Grid.ofRows
private theorem box11439_2_gram70_right_eq : splitChild? row11439Orientation.signs box11439_2_gram70_run0 0 0 3 10 (-133967693008528) true = box11439_2_gram70_right := by decide +kernel

private def box11439_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram70_left.bind (run row11439Orientation.signs 32 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3a1837083a253425363728172a05240a1a27187a02130321032a5a1838273a0736072a052a2718170213032102175a183518370838073817082a587a385a3a753))).map Grid.toRows)
private def box11439_2_gram71_run0 : Option (Grid 12) := box11439_2_gram71_run0Rows.map Grid.ofRows
private theorem box11439_2_gram71_run0_eq : (box11439_2_gram70_left.bind (run row11439Orientation.signs 32 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3a1837083a253425363728172a05240a1a27187a02130321032a5a1838273a0736072a052a2718170213032102175a183518370838073817082a587a385a3a753)) = box11439_2_gram71_run0 := by decide +kernel

private def box11439_2_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram71_run0.bind (run row11439Orientation.signs 32 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3))).map Grid.toRows)
private def box11439_2_gram71_run32 : Option (Grid 12) := box11439_2_gram71_run32Rows.map Grid.ofRows
private theorem box11439_2_gram71_run32_eq : (box11439_2_gram71_run0.bind (run row11439Orientation.signs 32 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3)) = box11439_2_gram71_run32 := by decide +kernel

private def box11439_2_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram71_run32.bind (run row11439Orientation.signs 3 0xa083a0628052))).map Grid.toRows)
private def box11439_2_gram71_run64 : Option (Grid 12) := box11439_2_gram71_run64Rows.map Grid.ofRows
private theorem box11439_2_gram71_run64_eq : (box11439_2_gram71_run32.bind (run row11439Orientation.signs 3 0xa083a0628052)) = box11439_2_gram71_run64 := by decide +kernel

private theorem box11439_2_gram71_run : box11439_2_gram70_left.bind (run row11439Orientation.signs 67 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3a1837083a253425363728172a05240a1a27187a02130321032a5a1838273a0736072a052a2718170213032102175a183518370838073817082a587a385a3a753) = box11439_2_gram71_run64 :=
  run_from_eq row11439Orientation.signs 32 35 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3a1837083a253425363728172a05240a1a27187a02130321032a5a1838273a0736072a052a2718170213032102175a183518370838073817082a587a385a3a753 box11439_2_gram71_run0_eq (run_from_eq row11439Orientation.signs 32 3 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3 box11439_2_gram71_run32_eq (box11439_2_gram71_run64_eq))

def box11439_2_gram71 : Tree 12 := .close 67 0xa083a0628052605265a060a882a6a0438672a05276a187a061a082504320a183a253a043817261726072a052805276a140a1823187a0425032402130432061204210321061a3a1837083a253425363728172a05240a1a27187a02130321032a5a1838273a0736072a052a2718170213032102175a183518370838073817082a587a385a3a753
private theorem box11439_2_gram71_checked : box11439_2_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram71_run (by decide +kernel)

private def box11439_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram70_right.bind (run row11439Orientation.signs 24 0xa430432032a54253a243a043a052a24132402130432032a5a240425040a1a183a07381707083a052a27676a587a3a753))).map Grid.toRows)
private def box11439_2_gram72_run0 : Option (Grid 12) := box11439_2_gram72_run0Rows.map Grid.ofRows
private theorem box11439_2_gram72_run0_eq : (box11439_2_gram70_right.bind (run row11439Orientation.signs 24 0xa430432032a54253a243a043a052a24132402130432032a5a240425040a1a183a07381707083a052a27676a587a3a753)) = box11439_2_gram72_run0 := by decide +kernel

private theorem box11439_2_gram72_run : box11439_2_gram70_right.bind (run row11439Orientation.signs 24 0xa430432032a54253a243a043a052a24132402130432032a5a240425040a1a183a07381707083a052a27676a587a3a753) = box11439_2_gram72_run0 :=
  box11439_2_gram72_run0_eq

def box11439_2_gram72 : Tree 12 := .close 24 0xa430432032a54253a243a043a052a24132402130432032a5a240425040a1a183a07381707083a052a27676a587a3a753
private theorem box11439_2_gram72_checked : box11439_2_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram70_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram72_run (by decide +kernel)

def box11439_2_gram70 : Tree 12 := .split 2 0x87537053 3 10 (-133967693008528) box11439_2_gram71 box11439_2_gram72
private theorem box11439_2_gram70_checked : box11439_2_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram66_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram70_run box11439_2_gram70_left_eq box11439_2_gram70_right_eq box11439_2_gram71_checked box11439_2_gram72_checked

def box11439_2_gram66 : Tree 12 := .split 1 0x85a3 3 5 (-46552940383380) box11439_2_gram67 box11439_2_gram70
private theorem box11439_2_gram66_checked : box11439_2_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram66_run box11439_2_gram66_left_eq box11439_2_gram66_right_eq box11439_2_gram67_checked box11439_2_gram70_checked

def box11439_2_gram60 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box11439_2_gram61 box11439_2_gram66
private theorem box11439_2_gram60_checked : box11439_2_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram60_run box11439_2_gram60_left_eq box11439_2_gram60_right_eq box11439_2_gram61_checked box11439_2_gram66_checked

private def box11439_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram59_right.bind (run row11439Orientation.signs 4 0x53a8853053a88530))).map Grid.toRows)
private def box11439_2_gram73_run0 : Option (Grid 12) := box11439_2_gram73_run0Rows.map Grid.ofRows
private theorem box11439_2_gram73_run0_eq : (box11439_2_gram59_right.bind (run row11439Orientation.signs 4 0x53a8853053a88530)) = box11439_2_gram73_run0 := by decide +kernel

private theorem box11439_2_gram73_run : box11439_2_gram59_right.bind (run row11439Orientation.signs 4 0x53a8853053a88530) = box11439_2_gram73_run0 :=
  box11439_2_gram73_run0_eq

def box11439_2_gram73 : Tree 12 := .close 4 0x53a8853053a88530
private theorem box11439_2_gram73_checked : box11439_2_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram73_run (by decide +kernel)

def box11439_2_gram59 : Tree 12 := .split 0 0x0 0 5 (157610525625455) box11439_2_gram60 box11439_2_gram73
private theorem box11439_2_gram59_checked : box11439_2_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram57_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram59_run box11439_2_gram59_left_eq box11439_2_gram59_right_eq box11439_2_gram60_checked box11439_2_gram73_checked

def box11439_2_gram57 : Tree 12 := .split 0 0x0 3 5 (-77352350842874) box11439_2_gram58 box11439_2_gram59
private theorem box11439_2_gram57_checked : box11439_2_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram56_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram57_run box11439_2_gram57_left_eq box11439_2_gram57_right_eq box11439_2_gram58_checked box11439_2_gram59_checked

private theorem box11439_2_gram74_run : box11439_2_gram56_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram56_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram56_right

private def box11439_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram56_right 0 0 3 5 (-77352350842874) false).map Grid.toRows)
private def box11439_2_gram74_left : Option (Grid 12) := box11439_2_gram74_leftRows.map Grid.ofRows
private theorem box11439_2_gram74_left_eq : splitChild? row11439Orientation.signs box11439_2_gram56_right 0 0 3 5 (-77352350842874) false = box11439_2_gram74_left := by decide +kernel

private def box11439_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram56_right 0 0 3 5 (-77352350842874) true).map Grid.toRows)
private def box11439_2_gram74_right : Option (Grid 12) := box11439_2_gram74_rightRows.map Grid.ofRows
private theorem box11439_2_gram74_right_eq : splitChild? row11439Orientation.signs box11439_2_gram56_right 0 0 3 5 (-77352350842874) true = box11439_2_gram74_right := by decide +kernel

private def box11439_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram74_left.bind (run row11439Orientation.signs 17 0x40524031428084308230431082a5a243504340313240431042534053403143508530))).map Grid.toRows)
private def box11439_2_gram75_run0 : Option (Grid 12) := box11439_2_gram75_run0Rows.map Grid.ofRows
private theorem box11439_2_gram75_run0_eq : (box11439_2_gram74_left.bind (run row11439Orientation.signs 17 0x40524031428084308230431082a5a243504340313240431042534053403143508530)) = box11439_2_gram75_run0 := by decide +kernel

private theorem box11439_2_gram75_run : box11439_2_gram74_left.bind (run row11439Orientation.signs 17 0x40524031428084308230431082a5a243504340313240431042534053403143508530) = box11439_2_gram75_run0 :=
  box11439_2_gram75_run0_eq

def box11439_2_gram75 : Tree 12 := .close 17 0x40524031428084308230431082a5a243504340313240431042534053403143508530
private theorem box11439_2_gram75_checked : box11439_2_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram74_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram75_run (by decide +kernel)

private theorem box11439_2_gram76_run : box11439_2_gram74_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram74_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram74_right

private def box11439_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram74_right 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box11439_2_gram76_left : Option (Grid 12) := box11439_2_gram76_leftRows.map Grid.ofRows
private theorem box11439_2_gram76_left_eq : splitChild? row11439Orientation.signs box11439_2_gram74_right 0 0 0 5 (157610525625455) false = box11439_2_gram76_left := by decide +kernel

private def box11439_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram74_right 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box11439_2_gram76_right : Option (Grid 12) := box11439_2_gram76_rightRows.map Grid.ofRows
private theorem box11439_2_gram76_right_eq : splitChild? row11439Orientation.signs box11439_2_gram74_right 0 0 0 5 (157610525625455) true = box11439_2_gram76_right := by decide +kernel

private theorem box11439_2_gram77_run : box11439_2_gram76_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram76_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram76_left

private def box11439_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram76_left 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box11439_2_gram77_left : Option (Grid 12) := box11439_2_gram77_leftRows.map Grid.ofRows
private theorem box11439_2_gram77_left_eq : splitChild? row11439Orientation.signs box11439_2_gram76_left 0 0 3 10 (-63039195157743) false = box11439_2_gram77_left := by decide +kernel

private def box11439_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram76_left 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box11439_2_gram77_right : Option (Grid 12) := box11439_2_gram77_rightRows.map Grid.ofRows
private theorem box11439_2_gram77_right_eq : splitChild? row11439Orientation.signs box11439_2_gram76_left 0 0 3 10 (-63039195157743) true = box11439_2_gram77_right := by decide +kernel

private theorem box11439_2_gram78_run : box11439_2_gram77_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram77_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram77_left

private def box11439_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram77_left 0 0 3 5 (-46552940383380) false).map Grid.toRows)
private def box11439_2_gram78_left : Option (Grid 12) := box11439_2_gram78_leftRows.map Grid.ofRows
private theorem box11439_2_gram78_left_eq : splitChild? row11439Orientation.signs box11439_2_gram77_left 0 0 3 5 (-46552940383380) false = box11439_2_gram78_left := by decide +kernel

private def box11439_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram77_left 0 0 3 5 (-46552940383380) true).map Grid.toRows)
private def box11439_2_gram78_right : Option (Grid 12) := box11439_2_gram78_rightRows.map Grid.ofRows
private theorem box11439_2_gram78_right_eq : splitChild? row11439Orientation.signs box11439_2_gram77_left 0 0 3 5 (-46552940383380) true = box11439_2_gram78_right := by decide +kernel

private def box11439_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram78_left.bind (run row11439Orientation.signs 26 0xa352a2713241213032a5a183a243327081704250431070a570838753a043a05240314310a27585a3a073a7534253405340314350))).map Grid.toRows)
private def box11439_2_gram79_run0 : Option (Grid 12) := box11439_2_gram79_run0Rows.map Grid.ofRows
private theorem box11439_2_gram79_run0_eq : (box11439_2_gram78_left.bind (run row11439Orientation.signs 26 0xa352a2713241213032a5a183a243327081704250431070a570838753a043a05240314310a27585a3a073a7534253405340314350)) = box11439_2_gram79_run0 := by decide +kernel

private theorem box11439_2_gram79_run : box11439_2_gram78_left.bind (run row11439Orientation.signs 26 0xa352a2713241213032a5a183a243327081704250431070a570838753a043a05240314310a27585a3a073a7534253405340314350) = box11439_2_gram79_run0 :=
  box11439_2_gram79_run0_eq

def box11439_2_gram79 : Tree 12 := .close 26 0xa352a2713241213032a5a183a243327081704250431070a570838753a043a05240314310a27585a3a073a7534253405340314350
private theorem box11439_2_gram79_checked : box11439_2_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram79_run (by decide +kernel)

private def box11439_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram78_right.bind (run row11439Orientation.signs 1 0xa753))).map Grid.toRows)
private def box11439_2_gram80_run0 : Option (Grid 12) := box11439_2_gram80_run0Rows.map Grid.ofRows
private theorem box11439_2_gram80_run0_eq : (box11439_2_gram78_right.bind (run row11439Orientation.signs 1 0xa753)) = box11439_2_gram80_run0 := by decide +kernel

private theorem box11439_2_gram80_run : box11439_2_gram78_right.bind (run row11439Orientation.signs 1 0xa753) = box11439_2_gram80_run0 :=
  box11439_2_gram80_run0_eq

private def box11439_2_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram80_run0 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box11439_2_gram80_left : Option (Grid 12) := box11439_2_gram80_leftRows.map Grid.ofRows
private theorem box11439_2_gram80_left_eq : splitChild? row11439Orientation.signs box11439_2_gram80_run0 0 0 0 5 (133967693008527) false = box11439_2_gram80_left := by decide +kernel

private def box11439_2_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram80_run0 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box11439_2_gram80_right : Option (Grid 12) := box11439_2_gram80_rightRows.map Grid.ofRows
private theorem box11439_2_gram80_right_eq : splitChild? row11439Orientation.signs box11439_2_gram80_run0 0 0 0 5 (133967693008527) true = box11439_2_gram80_right := by decide +kernel

private def box11439_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram80_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130))).map Grid.toRows)
private def box11439_2_gram81_run0 : Option (Grid 12) := box11439_2_gram81_run0Rows.map Grid.ofRows
private theorem box11439_2_gram81_run0_eq : (box11439_2_gram80_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130)) = box11439_2_gram81_run0 := by decide +kernel

private theorem box11439_2_gram81_run : box11439_2_gram80_left.bind (run row11439Orientation.signs 6 0xa273a2533250321021505130) = box11439_2_gram81_run0 :=
  box11439_2_gram81_run0_eq

def box11439_2_gram81 : Tree 12 := .close 6 0xa273a2533250321021505130
private theorem box11439_2_gram81_checked : box11439_2_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram81_run (by decide +kernel)

private def box11439_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram80_right.bind (run row11439Orientation.signs 32 0x10a440a3a183a043a352a152a052513232414031a2402130432032a54253a243a043a052403142504310321032a5a243403132708170217042504310a0737053405340314350))).map Grid.toRows)
private def box11439_2_gram82_run0 : Option (Grid 12) := box11439_2_gram82_run0Rows.map Grid.ofRows
private theorem box11439_2_gram82_run0_eq : (box11439_2_gram80_right.bind (run row11439Orientation.signs 32 0x10a440a3a183a043a352a152a052513232414031a2402130432032a54253a243a043a052403142504310321032a5a243403132708170217042504310a0737053405340314350)) = box11439_2_gram82_run0 := by decide +kernel

private def box11439_2_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram82_run0.bind (run row11439Orientation.signs 3 0x10a440a3a183))).map Grid.toRows)
private def box11439_2_gram82_run32 : Option (Grid 12) := box11439_2_gram82_run32Rows.map Grid.ofRows
private theorem box11439_2_gram82_run32_eq : (box11439_2_gram82_run0.bind (run row11439Orientation.signs 3 0x10a440a3a183)) = box11439_2_gram82_run32 := by decide +kernel

private theorem box11439_2_gram82_run : box11439_2_gram80_right.bind (run row11439Orientation.signs 35 0x10a440a3a183a043a352a152a052513232414031a2402130432032a54253a243a043a052403142504310321032a5a243403132708170217042504310a0737053405340314350) = box11439_2_gram82_run32 :=
  run_from_eq row11439Orientation.signs 32 3 0x10a440a3a183a043a352a152a052513232414031a2402130432032a54253a243a043a052403142504310321032a5a243403132708170217042504310a0737053405340314350 box11439_2_gram82_run0_eq (box11439_2_gram82_run32_eq)

def box11439_2_gram82 : Tree 12 := .close 35 0x10a440a3a183a043a352a152a052513232414031a2402130432032a54253a243a043a052403142504310321032a5a243403132708170217042504310a0737053405340314350
private theorem box11439_2_gram82_checked : box11439_2_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram82_run (by decide +kernel)

def box11439_2_gram80 : Tree 12 := .split 1 0xa753 0 5 (133967693008527) box11439_2_gram81 box11439_2_gram82
private theorem box11439_2_gram80_checked : box11439_2_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram80_run box11439_2_gram80_left_eq box11439_2_gram80_right_eq box11439_2_gram81_checked box11439_2_gram82_checked

def box11439_2_gram78 : Tree 12 := .split 0 0x0 3 5 (-46552940383380) box11439_2_gram79 box11439_2_gram80
private theorem box11439_2_gram78_checked : box11439_2_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram77_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram78_run box11439_2_gram78_left_eq box11439_2_gram78_right_eq box11439_2_gram79_checked box11439_2_gram80_checked

private def box11439_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram77_right.bind (run row11439Orientation.signs 4 0x4250403143a5a183))).map Grid.toRows)
private def box11439_2_gram83_run0 : Option (Grid 12) := box11439_2_gram83_run0Rows.map Grid.ofRows
private theorem box11439_2_gram83_run0_eq : (box11439_2_gram77_right.bind (run row11439Orientation.signs 4 0x4250403143a5a183)) = box11439_2_gram83_run0 := by decide +kernel

private theorem box11439_2_gram83_run : box11439_2_gram77_right.bind (run row11439Orientation.signs 4 0x4250403143a5a183) = box11439_2_gram83_run0 :=
  box11439_2_gram83_run0_eq

private def box11439_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram83_run0 0 0 3 5 (-46552940383380) false).map Grid.toRows)
private def box11439_2_gram83_left : Option (Grid 12) := box11439_2_gram83_leftRows.map Grid.ofRows
private theorem box11439_2_gram83_left_eq : splitChild? row11439Orientation.signs box11439_2_gram83_run0 0 0 3 5 (-46552940383380) false = box11439_2_gram83_left := by decide +kernel

private def box11439_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram83_run0 0 0 3 5 (-46552940383380) true).map Grid.toRows)
private def box11439_2_gram83_right : Option (Grid 12) := box11439_2_gram83_rightRows.map Grid.ofRows
private theorem box11439_2_gram83_right_eq : splitChild? row11439Orientation.signs box11439_2_gram83_run0 0 0 3 5 (-46552940383380) true = box11439_2_gram83_right := by decide +kernel

private def box11439_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130))).map Grid.toRows)
private def box11439_2_gram84_run0 : Option (Grid 12) := box11439_2_gram84_run0Rows.map Grid.ofRows
private theorem box11439_2_gram84_run0_eq : (box11439_2_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130)) = box11439_2_gram84_run0 := by decide +kernel

private theorem box11439_2_gram84_run : box11439_2_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130) = box11439_2_gram84_run0 :=
  box11439_2_gram84_run0_eq

def box11439_2_gram84 : Tree 12 := .close 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130
private theorem box11439_2_gram84_checked : box11439_2_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram84_run (by decide +kernel)

private theorem box11439_2_gram85_run : box11439_2_gram83_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram83_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram83_right

private def box11439_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram83_right 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box11439_2_gram85_left : Option (Grid 12) := box11439_2_gram85_leftRows.map Grid.ofRows
private theorem box11439_2_gram85_left_eq : splitChild? row11439Orientation.signs box11439_2_gram83_right 0 0 3 10 (-39396362540815) false = box11439_2_gram85_left := by decide +kernel

private def box11439_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram83_right 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box11439_2_gram85_right : Option (Grid 12) := box11439_2_gram85_rightRows.map Grid.ofRows
private theorem box11439_2_gram85_right_eq : splitChild? row11439Orientation.signs box11439_2_gram83_right 0 0 3 10 (-39396362540815) true = box11439_2_gram85_right := by decide +kernel

private theorem box11439_2_gram86_run : box11439_2_gram85_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram85_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram85_left

private def box11439_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram85_left 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box11439_2_gram86_left : Option (Grid 12) := box11439_2_gram86_leftRows.map Grid.ofRows
private theorem box11439_2_gram86_left_eq : splitChild? row11439Orientation.signs box11439_2_gram85_left 0 0 0 5 (133967693008527) false = box11439_2_gram86_left := by decide +kernel

private def box11439_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram85_left 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box11439_2_gram86_right : Option (Grid 12) := box11439_2_gram86_rightRows.map Grid.ofRows
private theorem box11439_2_gram86_right_eq : splitChild? row11439Orientation.signs box11439_2_gram85_left 0 0 0 5 (133967693008527) true = box11439_2_gram86_right := by decide +kernel

private def box11439_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram86_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130))).map Grid.toRows)
private def box11439_2_gram87_run0 : Option (Grid 12) := box11439_2_gram87_run0Rows.map Grid.ofRows
private theorem box11439_2_gram87_run0_eq : (box11439_2_gram86_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130)) = box11439_2_gram87_run0 := by decide +kernel

private theorem box11439_2_gram87_run : box11439_2_gram86_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130) = box11439_2_gram87_run0 :=
  box11439_2_gram87_run0_eq

def box11439_2_gram87 : Tree 12 := .close 6 0xa253a2433250321021505130
private theorem box11439_2_gram87_checked : box11439_2_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram86_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram87_run (by decide +kernel)

private def box11439_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram86_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250))).map Grid.toRows)
private def box11439_2_gram88_run0 : Option (Grid 12) := box11439_2_gram88_run0Rows.map Grid.ofRows
private theorem box11439_2_gram88_run0_eq : (box11439_2_gram86_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250)) = box11439_2_gram88_run0 := by decide +kernel

private theorem box11439_2_gram88_run : box11439_2_gram86_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250) = box11439_2_gram88_run0 :=
  box11439_2_gram88_run0_eq

def box11439_2_gram88 : Tree 12 := .close 8 0xa253a2433241213032a5a24343504250
private theorem box11439_2_gram88_checked : box11439_2_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram86_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram88_run (by decide +kernel)

def box11439_2_gram86 : Tree 12 := .split 0 0x0 0 5 (133967693008527) box11439_2_gram87 box11439_2_gram88
private theorem box11439_2_gram86_checked : box11439_2_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram85_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram86_run box11439_2_gram86_left_eq box11439_2_gram86_right_eq box11439_2_gram87_checked box11439_2_gram88_checked

private def box11439_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram85_right.bind (run row11439Orientation.signs 7 0xa253a2433241213032a5a24343a5))).map Grid.toRows)
private def box11439_2_gram89_run0 : Option (Grid 12) := box11439_2_gram89_run0Rows.map Grid.ofRows
private theorem box11439_2_gram89_run0_eq : (box11439_2_gram85_right.bind (run row11439Orientation.signs 7 0xa253a2433241213032a5a24343a5)) = box11439_2_gram89_run0 := by decide +kernel

private theorem box11439_2_gram89_run : box11439_2_gram85_right.bind (run row11439Orientation.signs 7 0xa253a2433241213032a5a24343a5) = box11439_2_gram89_run0 :=
  box11439_2_gram89_run0_eq

def box11439_2_gram89 : Tree 12 := .close 7 0xa253a2433241213032a5a24343a5
private theorem box11439_2_gram89_checked : box11439_2_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram85_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram89_run (by decide +kernel)

def box11439_2_gram85 : Tree 12 := .split 0 0x0 3 10 (-39396362540815) box11439_2_gram86 box11439_2_gram89
private theorem box11439_2_gram85_checked : box11439_2_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram83_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram85_run box11439_2_gram85_left_eq box11439_2_gram85_right_eq box11439_2_gram86_checked box11439_2_gram89_checked

def box11439_2_gram83 : Tree 12 := .split 4 0x4250403143a5a183 3 5 (-46552940383380) box11439_2_gram84 box11439_2_gram85
private theorem box11439_2_gram83_checked : box11439_2_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram83_run box11439_2_gram83_left_eq box11439_2_gram83_right_eq box11439_2_gram84_checked box11439_2_gram85_checked

def box11439_2_gram77 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box11439_2_gram78 box11439_2_gram83
private theorem box11439_2_gram77_checked : box11439_2_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram77_run box11439_2_gram77_left_eq box11439_2_gram77_right_eq box11439_2_gram78_checked box11439_2_gram83_checked

private def box11439_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052))).map Grid.toRows)
private def box11439_2_gram90_run0 : Option (Grid 12) := box11439_2_gram90_run0Rows.map Grid.ofRows
private theorem box11439_2_gram90_run0_eq : (box11439_2_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052)) = box11439_2_gram90_run0 := by decide +kernel

private theorem box11439_2_gram90_run : box11439_2_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052) = box11439_2_gram90_run0 :=
  box11439_2_gram90_run0_eq

def box11439_2_gram90 : Tree 12 := .close 10 0x3241213032a5a243324121704250431040537052
private theorem box11439_2_gram90_checked : box11439_2_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram90_run (by decide +kernel)

def box11439_2_gram76 : Tree 12 := .split 0 0x0 0 5 (157610525625455) box11439_2_gram77 box11439_2_gram90
private theorem box11439_2_gram76_checked : box11439_2_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram76_run box11439_2_gram76_left_eq box11439_2_gram76_right_eq box11439_2_gram77_checked box11439_2_gram90_checked

def box11439_2_gram74 : Tree 12 := .split 0 0x0 3 5 (-77352350842874) box11439_2_gram75 box11439_2_gram76
private theorem box11439_2_gram74_checked : box11439_2_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram74_run box11439_2_gram74_left_eq box11439_2_gram74_right_eq box11439_2_gram75_checked box11439_2_gram76_checked

def box11439_2_gram56 : Tree 12 := .split 3 0x327070526052 3 10 (-110324860391599) box11439_2_gram57 box11439_2_gram74
theorem box11439_2_gram56_checked : box11439_2_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram56_run box11439_2_gram56_left_eq box11439_2_gram56_right_eq box11439_2_gram57_checked box11439_2_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
