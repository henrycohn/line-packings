module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10459_14_start : Option (Grid 12) := box10459_14_startRows.map Grid.ofRows
private theorem box10459_14_start_eq : (some (angleStart row10459Pattern row10459Cuts (208959985835573, 209329421742506))) = box10459_14_start := by decide +kernel

private def box10459_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_start.bind (run row10459Orientation.signs 3 0x2130a0833270))).map Grid.toRows)
private def box10459_14_gram0_run0 : Option (Grid 12) := box10459_14_gram0_run0Rows.map Grid.ofRows
private theorem box10459_14_gram0_run0_eq : (box10459_14_start.bind (run row10459Orientation.signs 3 0x2130a0833270)) = box10459_14_gram0_run0 := by decide +kernel

private theorem box10459_14_gram0_run : box10459_14_start.bind (run row10459Orientation.signs 3 0x2130a0833270) = box10459_14_gram0_run0 :=
  box10459_14_gram0_run0_eq

private def box10459_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram0_run0 0 0 4 7 (-121068357304499) false).map Grid.toRows)
private def box10459_14_gram0_left : Option (Grid 12) := box10459_14_gram0_leftRows.map Grid.ofRows
private theorem box10459_14_gram0_left_eq : splitChild? row10459Orientation.signs box10459_14_gram0_run0 0 0 4 7 (-121068357304499) false = box10459_14_gram0_left := by decide +kernel

private def box10459_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram0_run0 0 0 4 7 (-121068357304499) true).map Grid.toRows)
private def box10459_14_gram0_right : Option (Grid 12) := box10459_14_gram0_rightRows.map Grid.ofRows
private theorem box10459_14_gram0_right_eq : splitChild? row10459Orientation.signs box10459_14_gram0_run0 0 0 4 7 (-121068357304499) true = box10459_14_gram0_right := by decide +kernel

private def box10459_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_14_gram1_run0 : Option (Grid 12) := box10459_14_gram1_run0Rows.map Grid.ofRows
private theorem box10459_14_gram1_run0_eq : (box10459_14_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_14_gram1_run0 := by decide +kernel

private theorem box10459_14_gram1_run : box10459_14_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_14_gram1_run0 :=
  box10459_14_gram1_run0_eq

def box10459_14_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_14_gram1_checked : box10459_14_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_14_gram1_run (by decide +kernel)

private def box10459_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram0_right.bind (run row10459Orientation.signs 12 0x403143804310403143804310403143804310403143804031))).map Grid.toRows)
private def box10459_14_gram2_run0 : Option (Grid 12) := box10459_14_gram2_run0Rows.map Grid.ofRows
private theorem box10459_14_gram2_run0_eq : (box10459_14_gram0_right.bind (run row10459Orientation.signs 12 0x403143804310403143804310403143804310403143804031)) = box10459_14_gram2_run0 := by decide +kernel

private theorem box10459_14_gram2_run : box10459_14_gram0_right.bind (run row10459Orientation.signs 12 0x403143804310403143804310403143804310403143804031) = box10459_14_gram2_run0 :=
  box10459_14_gram2_run0_eq

private def box10459_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram2_run0 0 0 3 4 (100065294834444) false).map Grid.toRows)
private def box10459_14_gram2_left : Option (Grid 12) := box10459_14_gram2_leftRows.map Grid.ofRows
private theorem box10459_14_gram2_left_eq : splitChild? row10459Orientation.signs box10459_14_gram2_run0 0 0 3 4 (100065294834444) false = box10459_14_gram2_left := by decide +kernel

private def box10459_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram2_run0 0 0 3 4 (100065294834444) true).map Grid.toRows)
private def box10459_14_gram2_right : Option (Grid 12) := box10459_14_gram2_rightRows.map Grid.ofRows
private theorem box10459_14_gram2_right_eq : splitChild? row10459Orientation.signs box10459_14_gram2_run0 0 0 3 4 (100065294834444) true = box10459_14_gram2_right := by decide +kernel

private def box10459_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram2_left.bind (run row10459Orientation.signs 6 0x438040314380403143804031))).map Grid.toRows)
private def box10459_14_gram3_run0 : Option (Grid 12) := box10459_14_gram3_run0Rows.map Grid.ofRows
private theorem box10459_14_gram3_run0_eq : (box10459_14_gram2_left.bind (run row10459Orientation.signs 6 0x438040314380403143804031)) = box10459_14_gram3_run0 := by decide +kernel

private theorem box10459_14_gram3_run : box10459_14_gram2_left.bind (run row10459Orientation.signs 6 0x438040314380403143804031) = box10459_14_gram3_run0 :=
  box10459_14_gram3_run0_eq

private def box10459_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram3_run0 0 0 4 7 (-83772964110420) false).map Grid.toRows)
private def box10459_14_gram3_left : Option (Grid 12) := box10459_14_gram3_leftRows.map Grid.ofRows
private theorem box10459_14_gram3_left_eq : splitChild? row10459Orientation.signs box10459_14_gram3_run0 0 0 4 7 (-83772964110420) false = box10459_14_gram3_left := by decide +kernel

private def box10459_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram3_run0 0 0 4 7 (-83772964110420) true).map Grid.toRows)
private def box10459_14_gram3_right : Option (Grid 12) := box10459_14_gram3_rightRows.map Grid.ofRows
private theorem box10459_14_gram3_right_eq : splitChild? row10459Orientation.signs box10459_14_gram3_run0 0 0 4 7 (-83772964110420) true = box10459_14_gram3_right := by decide +kernel

private def box10459_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram3_left.bind (run row10459Orientation.signs 5 0x21303270a054705454a7))).map Grid.toRows)
private def box10459_14_gram4_run0 : Option (Grid 12) := box10459_14_gram4_run0Rows.map Grid.ofRows
private theorem box10459_14_gram4_run0_eq : (box10459_14_gram3_left.bind (run row10459Orientation.signs 5 0x21303270a054705454a7)) = box10459_14_gram4_run0 := by decide +kernel

private theorem box10459_14_gram4_run : box10459_14_gram3_left.bind (run row10459Orientation.signs 5 0x21303270a054705454a7) = box10459_14_gram4_run0 :=
  box10459_14_gram4_run0_eq

private def box10459_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram4_run0 0 0 3 4 (76313238523931) false).map Grid.toRows)
private def box10459_14_gram4_left : Option (Grid 12) := box10459_14_gram4_leftRows.map Grid.ofRows
private theorem box10459_14_gram4_left_eq : splitChild? row10459Orientation.signs box10459_14_gram4_run0 0 0 3 4 (76313238523931) false = box10459_14_gram4_left := by decide +kernel

private def box10459_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram4_run0 0 0 3 4 (76313238523931) true).map Grid.toRows)
private def box10459_14_gram4_right : Option (Grid 12) := box10459_14_gram4_rightRows.map Grid.ofRows
private theorem box10459_14_gram4_right_eq : splitChild? row10459Orientation.signs box10459_14_gram4_run0 0 0 3 4 (76313238523931) true = box10459_14_gram4_right := by decide +kernel

private def box10459_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram4_left.bind (run row10459Orientation.signs 28 0xa254423180313240213042103240213042108143324021304273b073438032408230b3a84273a043804370434380a84042104083a0438043))).map Grid.toRows)
private def box10459_14_gram5_run0 : Option (Grid 12) := box10459_14_gram5_run0Rows.map Grid.ofRows
private theorem box10459_14_gram5_run0_eq : (box10459_14_gram4_left.bind (run row10459Orientation.signs 28 0xa254423180313240213042103240213042108143324021304273b073438032408230b3a84273a043804370434380a84042104083a0438043)) = box10459_14_gram5_run0 := by decide +kernel

private theorem box10459_14_gram5_run : box10459_14_gram4_left.bind (run row10459Orientation.signs 28 0xa254423180313240213042103240213042108143324021304273b073438032408230b3a84273a043804370434380a84042104083a0438043) = box10459_14_gram5_run0 :=
  box10459_14_gram5_run0_eq

private def box10459_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram5_run0 0 0 4 7 (-102420660707460) false).map Grid.toRows)
private def box10459_14_gram5_left : Option (Grid 12) := box10459_14_gram5_leftRows.map Grid.ofRows
private theorem box10459_14_gram5_left_eq : splitChild? row10459Orientation.signs box10459_14_gram5_run0 0 0 4 7 (-102420660707460) false = box10459_14_gram5_left := by decide +kernel

private def box10459_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram5_run0 0 0 4 7 (-102420660707460) true).map Grid.toRows)
private def box10459_14_gram5_right : Option (Grid 12) := box10459_14_gram5_rightRows.map Grid.ofRows
private theorem box10459_14_gram5_right_eq : splitChild? row10459Orientation.signs box10459_14_gram5_run0 0 0 4 7 (-102420660707460) true = box10459_14_gram5_right := by decide +kernel

private def box10459_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram5_left.bind (run row10459Orientation.signs 32 0x4281824142314280218021308210218782b5b2a3873282318031854032402140723071302130b3a854a75074a254708342738743814342314380a84032402130))).map Grid.toRows)
private def box10459_14_gram6_run0 : Option (Grid 12) := box10459_14_gram6_run0Rows.map Grid.ofRows
private theorem box10459_14_gram6_run0_eq : (box10459_14_gram5_left.bind (run row10459Orientation.signs 32 0x4281824142314280218021308210218782b5b2a3873282318031854032402140723071302130b3a854a75074a254708342738743814342314380a84032402130)) = box10459_14_gram6_run0 := by decide +kernel

private theorem box10459_14_gram6_run : box10459_14_gram5_left.bind (run row10459Orientation.signs 32 0x4281824142314280218021308210218782b5b2a3873282318031854032402140723071302130b3a854a75074a254708342738743814342314380a84032402130) = box10459_14_gram6_run0 :=
  box10459_14_gram6_run0_eq

def box10459_14_gram6 : Tree 12 := .close 32 0x4281824142314280218021308210218782b5b2a3873282318031854032402140723071302130b3a854a75074a254708342738743814342314380a84032402130
private theorem box10459_14_gram6_checked : box10459_14_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_14_gram6_run (by decide +kernel)

private def box10459_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram5_right.bind (run row10459Orientation.signs 18 0x54b0b480b0a8507470838743a043b0524380a84054a7a0745074b2a37083874370433240))).map Grid.toRows)
private def box10459_14_gram7_run0 : Option (Grid 12) := box10459_14_gram7_run0Rows.map Grid.ofRows
private theorem box10459_14_gram7_run0_eq : (box10459_14_gram5_right.bind (run row10459Orientation.signs 18 0x54b0b480b0a8507470838743a043b0524380a84054a7a0745074b2a37083874370433240)) = box10459_14_gram7_run0 := by decide +kernel

private theorem box10459_14_gram7_run : box10459_14_gram5_right.bind (run row10459Orientation.signs 18 0x54b0b480b0a8507470838743a043b0524380a84054a7a0745074b2a37083874370433240) = box10459_14_gram7_run0 :=
  box10459_14_gram7_run0_eq

def box10459_14_gram7 : Tree 12 := .close 18 0x54b0b480b0a8507470838743a043b0524380a84054a7a0745074b2a37083874370433240
private theorem box10459_14_gram7_checked : box10459_14_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_14_gram7_run (by decide +kernel)

def box10459_14_gram5 : Tree 12 := .split 28 0xa254423180313240213042103240213042108143324021304273b073438032408230b3a84273a043804370434380a84042104083a0438043 4 7 (-102420660707460) box10459_14_gram6 box10459_14_gram7
private theorem box10459_14_gram5_checked : box10459_14_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_14_gram5_run box10459_14_gram5_left_eq box10459_14_gram5_right_eq box10459_14_gram6_checked box10459_14_gram7_checked

private def box10459_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram4_right.bind (run row10459Orientation.signs 18 0x3240a074703242313240827142318230213032404210427387438143a043804370434031))).map Grid.toRows)
private def box10459_14_gram8_run0 : Option (Grid 12) := box10459_14_gram8_run0Rows.map Grid.ofRows
private theorem box10459_14_gram8_run0_eq : (box10459_14_gram4_right.bind (run row10459Orientation.signs 18 0x3240a074703242313240827142318230213032404210427387438143a043804370434031)) = box10459_14_gram8_run0 := by decide +kernel

private theorem box10459_14_gram8_run : box10459_14_gram4_right.bind (run row10459Orientation.signs 18 0x3240a074703242313240827142318230213032404210427387438143a043804370434031) = box10459_14_gram8_run0 :=
  box10459_14_gram8_run0_eq

private def box10459_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram8_run0 0 0 4 7 (-102420660707460) false).map Grid.toRows)
private def box10459_14_gram8_left : Option (Grid 12) := box10459_14_gram8_leftRows.map Grid.ofRows
private theorem box10459_14_gram8_left_eq : splitChild? row10459Orientation.signs box10459_14_gram8_run0 0 0 4 7 (-102420660707460) false = box10459_14_gram8_left := by decide +kernel

private def box10459_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram8_run0 0 0 4 7 (-102420660707460) true).map Grid.toRows)
private def box10459_14_gram8_right : Option (Grid 12) := box10459_14_gram8_rightRows.map Grid.ofRows
private theorem box10459_14_gram8_right_eq : splitChild? row10459Orientation.signs box10459_14_gram8_run0 0 0 4 7 (-102420660707460) true = box10459_14_gram8_right := by decide +kernel

private def box10459_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram8_left.bind (run row10459Orientation.signs 32 0xb743b782b4824382b45287428732824132414231428072302130b2a8218782b574a5a254b2a3807387437043437287327032a84085408240324072307130b3a854a7a274a0745074a2544273807387437043703242312130))).map Grid.toRows)
private def box10459_14_gram9_run0 : Option (Grid 12) := box10459_14_gram9_run0Rows.map Grid.ofRows
private theorem box10459_14_gram9_run0_eq : (box10459_14_gram8_left.bind (run row10459Orientation.signs 32 0xb743b782b4824382b45287428732824132414231428072302130b2a8218782b574a5a254b2a3807387437043437287327032a84085408240324072307130b3a854a7a274a0745074a2544273807387437043703242312130)) = box10459_14_gram9_run0 := by decide +kernel

private def box10459_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram9_run0.bind (run row10459Orientation.signs 12 0xb743b782b4824382b4528742873282413241423142807230))).map Grid.toRows)
private def box10459_14_gram9_run32 : Option (Grid 12) := box10459_14_gram9_run32Rows.map Grid.ofRows
private theorem box10459_14_gram9_run32_eq : (box10459_14_gram9_run0.bind (run row10459Orientation.signs 12 0xb743b782b4824382b4528742873282413241423142807230)) = box10459_14_gram9_run32 := by decide +kernel

private theorem box10459_14_gram9_run : box10459_14_gram8_left.bind (run row10459Orientation.signs 44 0xb743b782b4824382b45287428732824132414231428072302130b2a8218782b574a5a254b2a3807387437043437287327032a84085408240324072307130b3a854a7a274a0745074a2544273807387437043703242312130) = box10459_14_gram9_run32 :=
  run_from_eq row10459Orientation.signs 32 12 0xb743b782b4824382b45287428732824132414231428072302130b2a8218782b574a5a254b2a3807387437043437287327032a84085408240324072307130b3a854a7a274a0745074a2544273807387437043703242312130 box10459_14_gram9_run0_eq (box10459_14_gram9_run32_eq)

def box10459_14_gram9 : Tree 12 := .close 44 0xb743b782b4824382b45287428732824132414231428072302130b2a8218782b574a5a254b2a3807387437043437287327032a84085408240324072307130b3a854a7a274a0745074a2544273807387437043703242312130
private theorem box10459_14_gram9_checked : box10459_14_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_14_gram9_run (by decide +kernel)

private def box10459_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram8_right.bind (run row10459Orientation.signs 17 0x82b58540b2a882b55074a254b2a3854082403240b3a854a75074a2544231a8402130))).map Grid.toRows)
private def box10459_14_gram10_run0 : Option (Grid 12) := box10459_14_gram10_run0Rows.map Grid.ofRows
private theorem box10459_14_gram10_run0_eq : (box10459_14_gram8_right.bind (run row10459Orientation.signs 17 0x82b58540b2a882b55074a254b2a3854082403240b3a854a75074a2544231a8402130)) = box10459_14_gram10_run0 := by decide +kernel

private theorem box10459_14_gram10_run : box10459_14_gram8_right.bind (run row10459Orientation.signs 17 0x82b58540b2a882b55074a254b2a3854082403240b3a854a75074a2544231a8402130) = box10459_14_gram10_run0 :=
  box10459_14_gram10_run0_eq

private def box10459_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram10_run0 0 0 3 4 (88189266679187) false).map Grid.toRows)
private def box10459_14_gram10_left : Option (Grid 12) := box10459_14_gram10_leftRows.map Grid.ofRows
private theorem box10459_14_gram10_left_eq : splitChild? row10459Orientation.signs box10459_14_gram10_run0 0 0 3 4 (88189266679187) false = box10459_14_gram10_left := by decide +kernel

private def box10459_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram10_run0 0 0 3 4 (88189266679187) true).map Grid.toRows)
private def box10459_14_gram10_right : Option (Grid 12) := box10459_14_gram10_rightRows.map Grid.ofRows
private theorem box10459_14_gram10_right_eq : splitChild? row10459Orientation.signs box10459_14_gram10_run0 0 0 3 4 (88189266679187) true = box10459_14_gram10_right := by decide +kernel

private def box10459_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram10_left.bind (run row10459Orientation.signs 20 0x40b8b452b052504242314280b2a882b54283a8408540824032402130a07450748043704340313240))).map Grid.toRows)
private def box10459_14_gram11_run0 : Option (Grid 12) := box10459_14_gram11_run0Rows.map Grid.ofRows
private theorem box10459_14_gram11_run0_eq : (box10459_14_gram10_left.bind (run row10459Orientation.signs 20 0x40b8b452b052504242314280b2a882b54283a8408540824032402130a07450748043704340313240)) = box10459_14_gram11_run0 := by decide +kernel

private theorem box10459_14_gram11_run : box10459_14_gram10_left.bind (run row10459Orientation.signs 20 0x40b8b452b052504242314280b2a882b54283a8408540824032402130a07450748043704340313240) = box10459_14_gram11_run0 :=
  box10459_14_gram11_run0_eq

def box10459_14_gram11 : Tree 12 := .close 20 0x40b8b452b052504242314280b2a882b54283a8408540824032402130a07450748043704340313240
private theorem box10459_14_gram11_checked : box10459_14_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_14_gram11_run (by decide +kernel)

private def box10459_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram10_right.bind (run row10459Orientation.signs 17 0xb0848043b452b05250424231428021303210b2a821844273a2438243814342314031))).map Grid.toRows)
private def box10459_14_gram12_run0 : Option (Grid 12) := box10459_14_gram12_run0Rows.map Grid.ofRows
private theorem box10459_14_gram12_run0_eq : (box10459_14_gram10_right.bind (run row10459Orientation.signs 17 0xb0848043b452b05250424231428021303210b2a821844273a2438243814342314031)) = box10459_14_gram12_run0 := by decide +kernel

private theorem box10459_14_gram12_run : box10459_14_gram10_right.bind (run row10459Orientation.signs 17 0xb0848043b452b05250424231428021303210b2a821844273a2438243814342314031) = box10459_14_gram12_run0 :=
  box10459_14_gram12_run0_eq

def box10459_14_gram12 : Tree 12 := .close 17 0xb0848043b452b05250424231428021303210b2a821844273a2438243814342314031
private theorem box10459_14_gram12_checked : box10459_14_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_14_gram12_run (by decide +kernel)

def box10459_14_gram10 : Tree 12 := .split 17 0x82b58540b2a882b55074a254b2a3854082403240b3a854a75074a2544231a8402130 3 4 (88189266679187) box10459_14_gram11 box10459_14_gram12
private theorem box10459_14_gram10_checked : box10459_14_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_14_gram10_run box10459_14_gram10_left_eq box10459_14_gram10_right_eq box10459_14_gram11_checked box10459_14_gram12_checked

def box10459_14_gram8 : Tree 12 := .split 18 0x3240a074703242313240827142318230213032404210427387438143a043804370434031 4 7 (-102420660707460) box10459_14_gram9 box10459_14_gram10
private theorem box10459_14_gram8_checked : box10459_14_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_14_gram8_run box10459_14_gram8_left_eq box10459_14_gram8_right_eq box10459_14_gram9_checked box10459_14_gram10_checked

def box10459_14_gram4 : Tree 12 := .split 5 0x21303270a054705454a7 3 4 (76313238523931) box10459_14_gram5 box10459_14_gram8
private theorem box10459_14_gram4_checked : box10459_14_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_14_gram4_run box10459_14_gram4_left_eq box10459_14_gram4_right_eq box10459_14_gram5_checked box10459_14_gram8_checked

private def box10459_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram3_right.bind (run row10459Orientation.signs 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a97451977495a05453405497))).map Grid.toRows)
private def box10459_14_gram13_run0 : Option (Grid 12) := box10459_14_gram13_run0Rows.map Grid.ofRows
private theorem box10459_14_gram13_run0_eq : (box10459_14_gram3_right.bind (run row10459Orientation.signs 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a97451977495a05453405497)) = box10459_14_gram13_run0 := by decide +kernel

private theorem box10459_14_gram13_run : box10459_14_gram3_right.bind (run row10459Orientation.signs 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a97451977495a05453405497) = box10459_14_gram13_run0 :=
  box10459_14_gram13_run0_eq

private def box10459_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram13_run0 0 0 3 4 (76313238523931) false).map Grid.toRows)
private def box10459_14_gram13_left : Option (Grid 12) := box10459_14_gram13_leftRows.map Grid.ofRows
private theorem box10459_14_gram13_left_eq : splitChild? row10459Orientation.signs box10459_14_gram13_run0 0 0 3 4 (76313238523931) false = box10459_14_gram13_left := by decide +kernel

private def box10459_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram13_run0 0 0 3 4 (76313238523931) true).map Grid.toRows)
private def box10459_14_gram13_right : Option (Grid 12) := box10459_14_gram13_rightRows.map Grid.ofRows
private theorem box10459_14_gram13_right_eq : splitChild? row10459Orientation.signs box10459_14_gram13_run0 0 0 3 4 (76313238523931) true = box10459_14_gram13_right := by decide +kernel

private def box10459_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram13_left.bind (run row10459Orientation.signs 30 0xa150a130a0b850b8b0a8a397a0745074935470838743a04380437043b0524380a84085405397b0755374a07450749354708340838743804370434031))).map Grid.toRows)
private def box10459_14_gram14_run0 : Option (Grid 12) := box10459_14_gram14_run0Rows.map Grid.ofRows
private theorem box10459_14_gram14_run0_eq : (box10459_14_gram13_left.bind (run row10459Orientation.signs 30 0xa150a130a0b850b8b0a8a397a0745074935470838743a04380437043b0524380a84085405397b0755374a07450749354708340838743804370434031)) = box10459_14_gram14_run0 := by decide +kernel

private theorem box10459_14_gram14_run : box10459_14_gram13_left.bind (run row10459Orientation.signs 30 0xa150a130a0b850b8b0a8a397a0745074935470838743a04380437043b0524380a84085405397b0755374a07450749354708340838743804370434031) = box10459_14_gram14_run0 :=
  box10459_14_gram14_run0_eq

def box10459_14_gram14 : Tree 12 := .close 30 0xa150a130a0b850b8b0a8a397a0745074935470838743a04380437043b0524380a84085405397b0755374a07450749354708340838743804370434031
private theorem box10459_14_gram14_checked : box10459_14_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_14_gram14_run (by decide +kernel)

private def box10459_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram13_right.bind (run row10459Orientation.signs 14 0xb3a84271a84087404210b09590a4a07442a37143a043804370434031))).map Grid.toRows)
private def box10459_14_gram15_run0 : Option (Grid 12) := box10459_14_gram15_run0Rows.map Grid.ofRows
private theorem box10459_14_gram15_run0_eq : (box10459_14_gram13_right.bind (run row10459Orientation.signs 14 0xb3a84271a84087404210b09590a4a07442a37143a043804370434031)) = box10459_14_gram15_run0 := by decide +kernel

private theorem box10459_14_gram15_run : box10459_14_gram13_right.bind (run row10459Orientation.signs 14 0xb3a84271a84087404210b09590a4a07442a37143a043804370434031) = box10459_14_gram15_run0 :=
  box10459_14_gram15_run0_eq

private def box10459_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram15_run0 0 0 3 4 (88189266679187) false).map Grid.toRows)
private def box10459_14_gram15_left : Option (Grid 12) := box10459_14_gram15_leftRows.map Grid.ofRows
private theorem box10459_14_gram15_left_eq : splitChild? row10459Orientation.signs box10459_14_gram15_run0 0 0 3 4 (88189266679187) false = box10459_14_gram15_left := by decide +kernel

private def box10459_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_14_gram15_run0 0 0 3 4 (88189266679187) true).map Grid.toRows)
private def box10459_14_gram15_right : Option (Grid 12) := box10459_14_gram15_rightRows.map Grid.ofRows
private theorem box10459_14_gram15_right_eq : splitChild? row10459Orientation.signs box10459_14_gram15_run0 0 0 3 4 (88189266679187) true = box10459_14_gram15_right := by decide +kernel

private def box10459_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram15_left.bind (run row10459Orientation.signs 10 0x54b0b480b0a8b052a840a0745074a04370434031))).map Grid.toRows)
private def box10459_14_gram16_run0 : Option (Grid 12) := box10459_14_gram16_run0Rows.map Grid.ofRows
private theorem box10459_14_gram16_run0_eq : (box10459_14_gram15_left.bind (run row10459Orientation.signs 10 0x54b0b480b0a8b052a840a0745074a04370434031)) = box10459_14_gram16_run0 := by decide +kernel

private theorem box10459_14_gram16_run : box10459_14_gram15_left.bind (run row10459Orientation.signs 10 0x54b0b480b0a8b052a840a0745074a04370434031) = box10459_14_gram16_run0 :=
  box10459_14_gram16_run0_eq

def box10459_14_gram16 : Tree 12 := .close 10 0x54b0b480b0a8b052a840a0745074a04370434031
private theorem box10459_14_gram16_checked : box10459_14_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box10459_14_gram16_run (by decide +kernel)

private def box10459_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram15_right.bind (run row10459Orientation.signs 25 0xb054504354b0b480b450b0a85397b052b271b4a0a8402130b0a89374a0745074b183718387438143a0438043704340313240))).map Grid.toRows)
private def box10459_14_gram17_run0 : Option (Grid 12) := box10459_14_gram17_run0Rows.map Grid.ofRows
private theorem box10459_14_gram17_run0_eq : (box10459_14_gram15_right.bind (run row10459Orientation.signs 25 0xb054504354b0b480b450b0a85397b052b271b4a0a8402130b0a89374a0745074b183718387438143a0438043704340313240)) = box10459_14_gram17_run0 := by decide +kernel

private theorem box10459_14_gram17_run : box10459_14_gram15_right.bind (run row10459Orientation.signs 25 0xb054504354b0b480b450b0a85397b052b271b4a0a8402130b0a89374a0745074b183718387438143a0438043704340313240) = box10459_14_gram17_run0 :=
  box10459_14_gram17_run0_eq

def box10459_14_gram17 : Tree 12 := .close 25 0xb054504354b0b480b450b0a85397b052b271b4a0a8402130b0a89374a0745074b183718387438143a0438043704340313240
private theorem box10459_14_gram17_checked : box10459_14_gram17.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box10459_14_gram17_run (by decide +kernel)

def box10459_14_gram15 : Tree 12 := .split 14 0xb3a84271a84087404210b09590a4a07442a37143a043804370434031 3 4 (88189266679187) box10459_14_gram16 box10459_14_gram17
private theorem box10459_14_gram15_checked : box10459_14_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box10459_14_gram15_run box10459_14_gram15_left_eq box10459_14_gram15_right_eq box10459_14_gram16_checked box10459_14_gram17_checked

def box10459_14_gram13 : Tree 12 := .split 19 0x5397b7957495b295935495a7a974749595a7a9745374749595a7a97451977495a05453405497 3 4 (76313238523931) box10459_14_gram14 box10459_14_gram15
private theorem box10459_14_gram13_checked : box10459_14_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_14_gram13_run box10459_14_gram13_left_eq box10459_14_gram13_right_eq box10459_14_gram14_checked box10459_14_gram15_checked

def box10459_14_gram3 : Tree 12 := .split 6 0x438040314380403143804031 4 7 (-83772964110420) box10459_14_gram4 box10459_14_gram13
private theorem box10459_14_gram3_checked : box10459_14_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_14_gram3_run box10459_14_gram3_left_eq box10459_14_gram3_right_eq box10459_14_gram4_checked box10459_14_gram13_checked

private def box10459_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram2_right.bind (run row10459Orientation.signs 32 0x428082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240213043104210403132404310421042a340314310))).map Grid.toRows)
private def box10459_14_gram18_run0 : Option (Grid 12) := box10459_14_gram18_run0Rows.map Grid.ofRows
private theorem box10459_14_gram18_run0_eq : (box10459_14_gram2_right.bind (run row10459Orientation.signs 32 0x428082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240213043104210403132404310421042a340314310)) = box10459_14_gram18_run0 := by decide +kernel

private def box10459_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_14_gram18_run0.bind (run row10459Orientation.signs 10 0x428082bab2a882b5b2a3a2434231a84085408240))).map Grid.toRows)
private def box10459_14_gram18_run32 : Option (Grid 12) := box10459_14_gram18_run32Rows.map Grid.ofRows
private theorem box10459_14_gram18_run32_eq : (box10459_14_gram18_run0.bind (run row10459Orientation.signs 10 0x428082bab2a882b5b2a3a2434231a84085408240)) = box10459_14_gram18_run32 := by decide +kernel

private theorem box10459_14_gram18_run : box10459_14_gram2_right.bind (run row10459Orientation.signs 42 0x428082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240213043104210403132404310421042a340314310) = box10459_14_gram18_run32 :=
  run_from_eq row10459Orientation.signs 32 10 0x428082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240213043104210403132404310421042a340314310 box10459_14_gram18_run0_eq (box10459_14_gram18_run32_eq)

def box10459_14_gram18 : Tree 12 := .close 42 0x428082bab2a882b5b2a3a2434231a840854082403240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240213043104210403132404310421042a340314310
private theorem box10459_14_gram18_checked : box10459_14_gram18.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_14_gram18_run (by decide +kernel)

def box10459_14_gram2 : Tree 12 := .split 12 0x403143804310403143804310403143804310403143804031 3 4 (100065294834444) box10459_14_gram3 box10459_14_gram18
private theorem box10459_14_gram2_checked : box10459_14_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_14_gram2_run box10459_14_gram2_left_eq box10459_14_gram2_right_eq box10459_14_gram3_checked box10459_14_gram18_checked

def box10459_14_gram0 : Tree 12 := .split 3 0x2130a0833270 4 7 (-121068357304499) box10459_14_gram1 box10459_14_gram2
private theorem box10459_14_gram0_checked : box10459_14_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_14_start = true :=
  Tree.checkToFrom_split_eq box10459_14_gram0_run box10459_14_gram0_left_eq box10459_14_gram0_right_eq box10459_14_gram1_checked box10459_14_gram2_checked

def box10459_14 : CoherenceTree 12 := .box box10459_14_gram0

theorem box10459_14_checked : box10459_14.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10459_14_gram0)
    box10459_14_start_eq box10459_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
