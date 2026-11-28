module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11.Bounds

/-! # Gram checks for row 11104 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_11_gram28_run : box11104_11_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_11_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_11_gram2_right

private def box11104_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram2_right 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11104_11_gram28_left : Option (Grid 12) := box11104_11_gram28_leftRows.map Grid.ofRows
private theorem box11104_11_gram28_left_eq : splitChild? row11104Orientation.signs box11104_11_gram2_right 0 0 3 4 (64819588331418) false = box11104_11_gram28_left := by decide +kernel

private def box11104_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram2_right 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11104_11_gram28_right : Option (Grid 12) := box11104_11_gram28_rightRows.map Grid.ofRows
private theorem box11104_11_gram28_right_eq : splitChild? row11104Orientation.signs box11104_11_gram2_right 0 0 3 4 (64819588331418) true = box11104_11_gram28_right := by decide +kernel

private def box11104_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram28_left.bind (run row11104Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11104_11_gram29_run0 : Option (Grid 12) := box11104_11_gram29_run0Rows.map Grid.ofRows
private theorem box11104_11_gram29_run0_eq : (box11104_11_gram28_left.bind (run row11104Orientation.signs 3 0x321021404031)) = box11104_11_gram29_run0 := by decide +kernel

private theorem box11104_11_gram29_run : box11104_11_gram28_left.bind (run row11104Orientation.signs 3 0x321021404031) = box11104_11_gram29_run0 :=
  box11104_11_gram29_run0_eq

private def box11104_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram29_run0 0 0 3 6 (90376356940017) false).map Grid.toRows)
private def box11104_11_gram29_left : Option (Grid 12) := box11104_11_gram29_leftRows.map Grid.ofRows
private theorem box11104_11_gram29_left_eq : splitChild? row11104Orientation.signs box11104_11_gram29_run0 0 0 3 6 (90376356940017) false = box11104_11_gram29_left := by decide +kernel

private def box11104_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram29_run0 0 0 3 6 (90376356940017) true).map Grid.toRows)
private def box11104_11_gram29_right : Option (Grid 12) := box11104_11_gram29_rightRows.map Grid.ofRows
private theorem box11104_11_gram29_right_eq : splitChild? row11104Orientation.signs box11104_11_gram29_run0 0 0 3 6 (90376356940017) true = box11104_11_gram29_right := by decide +kernel

private theorem box11104_11_gram30_run : box11104_11_gram29_left.bind (run row11104Orientation.signs 0 0x0) = box11104_11_gram29_left :=
  run_from_zero row11104Orientation.signs 0 box11104_11_gram29_left

private def box11104_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram29_left 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11104_11_gram30_left : Option (Grid 12) := box11104_11_gram30_leftRows.map Grid.ofRows
private theorem box11104_11_gram30_left_eq : splitChild? row11104Orientation.signs box11104_11_gram29_left 0 0 3 4 (45157779368258) false = box11104_11_gram30_left := by decide +kernel

private def box11104_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram29_left 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11104_11_gram30_right : Option (Grid 12) := box11104_11_gram30_rightRows.map Grid.ofRows
private theorem box11104_11_gram30_right_eq : splitChild? row11104Orientation.signs box11104_11_gram29_left 0 0 3 4 (45157779368258) true = box11104_11_gram30_right := by decide +kernel

private def box11104_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram30_left.bind (run row11104Orientation.signs 2 0x65434031))).map Grid.toRows)
private def box11104_11_gram31_run0 : Option (Grid 12) := box11104_11_gram31_run0Rows.map Grid.ofRows
private theorem box11104_11_gram31_run0_eq : (box11104_11_gram30_left.bind (run row11104Orientation.signs 2 0x65434031)) = box11104_11_gram31_run0 := by decide +kernel

private theorem box11104_11_gram31_run : box11104_11_gram30_left.bind (run row11104Orientation.signs 2 0x65434031) = box11104_11_gram31_run0 :=
  box11104_11_gram31_run0_eq

private def box11104_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram31_run0 0 0 3 6 (79562959184197) false).map Grid.toRows)
private def box11104_11_gram31_left : Option (Grid 12) := box11104_11_gram31_leftRows.map Grid.ofRows
private theorem box11104_11_gram31_left_eq : splitChild? row11104Orientation.signs box11104_11_gram31_run0 0 0 3 6 (79562959184197) false = box11104_11_gram31_left := by decide +kernel

private def box11104_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram31_run0 0 0 3 6 (79562959184197) true).map Grid.toRows)
private def box11104_11_gram31_right : Option (Grid 12) := box11104_11_gram31_rightRows.map Grid.ofRows
private theorem box11104_11_gram31_right_eq : splitChild? row11104Orientation.signs box11104_11_gram31_run0 0 0 3 6 (79562959184197) true = box11104_11_gram31_right := by decide +kernel

private def box11104_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram31_left.bind (run row11104Orientation.signs 10 0x70637562603161948193b67372639143b3979364))).map Grid.toRows)
private def box11104_11_gram32_run0 : Option (Grid 12) := box11104_11_gram32_run0Rows.map Grid.ofRows
private theorem box11104_11_gram32_run0_eq : (box11104_11_gram31_left.bind (run row11104Orientation.signs 10 0x70637562603161948193b67372639143b3979364)) = box11104_11_gram32_run0 := by decide +kernel

private theorem box11104_11_gram32_run : box11104_11_gram31_left.bind (run row11104Orientation.signs 10 0x70637562603161948193b67372639143b3979364) = box11104_11_gram32_run0 :=
  box11104_11_gram32_run0_eq

private def box11104_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram32_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11104_11_gram32_left : Option (Grid 12) := box11104_11_gram32_leftRows.map Grid.ofRows
private theorem box11104_11_gram32_left_eq : splitChild? row11104Orientation.signs box11104_11_gram32_run0 0 0 3 4 (35326874886678) false = box11104_11_gram32_left := by decide +kernel

private def box11104_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram32_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11104_11_gram32_right : Option (Grid 12) := box11104_11_gram32_rightRows.map Grid.ofRows
private theorem box11104_11_gram32_right_eq : splitChild? row11104Orientation.signs box11104_11_gram32_run0 0 0 3 4 (35326874886678) true = box11104_11_gram32_right := by decide +kernel

private def box11104_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram32_left.bind (run row11104Orientation.signs 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031752132602140a3768493726351637063a643914390436532726160313260a7b9b397b197a376a394a674976493649164b1837463716381436143604340317430))).map Grid.toRows)
private def box11104_11_gram33_run0 : Option (Grid 12) := box11104_11_gram33_run0Rows.map Grid.ofRows
private theorem box11104_11_gram33_run0_eq : (box11104_11_gram32_left.bind (run row11104Orientation.signs 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031752132602140a3768493726351637063a643914390436532726160313260a7b9b397b197a376a394a674976493649164b1837463716381436143604340317430)) = box11104_11_gram33_run0 := by decide +kernel

private def box11104_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram33_run0.bind (run row11104Orientation.signs 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031))).map Grid.toRows)
private def box11104_11_gram33_run32 : Option (Grid 12) := box11104_11_gram33_run32Rows.map Grid.ofRows
private theorem box11104_11_gram33_run32_eq : (box11104_11_gram33_run0.bind (run row11104Orientation.signs 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031)) = box11104_11_gram33_run32 := by decide +kernel

private def box11104_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram33_run32.bind (run row11104Orientation.signs 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483))).map Grid.toRows)
private def box11104_11_gram33_run64 : Option (Grid 12) := box11104_11_gram33_run64Rows.map Grid.ofRows
private theorem box11104_11_gram33_run64_eq : (box11104_11_gram33_run32.bind (run row11104Orientation.signs 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483)) = box11104_11_gram33_run64 := by decide +kernel

private theorem box11104_11_gram33_run : box11104_11_gram32_left.bind (run row11104Orientation.signs 96 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031752132602140a3768493726351637063a643914390436532726160313260a7b9b397b197a376a394a674976493649164b1837463716381436143604340317430) = box11104_11_gram33_run64 :=
  run_from_eq row11104Orientation.signs 32 64 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031752132602140a3768493726351637063a643914390436532726160313260a7b9b397b197a376a394a674976493649164b1837463716381436143604340317430 box11104_11_gram33_run0_eq (run_from_eq row11104Orientation.signs 32 32 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031 box11104_11_gram33_run32_eq (box11104_11_gram33_run64_eq))

def box11104_11_gram33 : Tree 12 := .close 96 0xb1a4a154b4835463a1b2b1725162b342b2717261725165212130b28575a4a25482543254426351636543514354ba3254b483b573b34254bab2a575a4a254b483b573a243b34254bab2a5b285a37575a4a254b573a24354ba75b8a376b573a64382438790a37675a4b4838763b563756354634263a643864380436532b6719031752132602140a3768493726351637063a643914390436532726160313260a7b9b397b197a376a394a674976493649164b1837463716381436143604340317430
private theorem box11104_11_gram33_checked : box11104_11_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram33_run (by decide +kernel)

private def box11104_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram32_right.bind (run row11104Orientation.signs 19 0x327575a454a3756354637263754365325432a3413240a7b9a197a376a6749764746340317430))).map Grid.toRows)
private def box11104_11_gram34_run0 : Option (Grid 12) := box11104_11_gram34_run0Rows.map Grid.ofRows
private theorem box11104_11_gram34_run0_eq : (box11104_11_gram32_right.bind (run row11104Orientation.signs 19 0x327575a454a3756354637263754365325432a3413240a7b9a197a376a6749764746340317430)) = box11104_11_gram34_run0 := by decide +kernel

private theorem box11104_11_gram34_run : box11104_11_gram32_right.bind (run row11104Orientation.signs 19 0x327575a454a3756354637263754365325432a3413240a7b9a197a376a6749764746340317430) = box11104_11_gram34_run0 :=
  box11104_11_gram34_run0_eq

def box11104_11_gram34 : Tree 12 := .close 19 0x327575a454a3756354637263754365325432a3413240a7b9a197a376a6749764746340317430
private theorem box11104_11_gram34_checked : box11104_11_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram34_run (by decide +kernel)

def box11104_11_gram32 : Tree 12 := .split 10 0x70637562603161948193b67372639143b3979364 3 4 (35326874886678) box11104_11_gram33 box11104_11_gram34
private theorem box11104_11_gram32_checked : box11104_11_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram32_run box11104_11_gram32_left_eq box11104_11_gram32_right_eq box11104_11_gram33_checked box11104_11_gram34_checked

private def box11104_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram31_right.bind (run row11104Orientation.signs 3 0x706360436031))).map Grid.toRows)
private def box11104_11_gram35_run0 : Option (Grid 12) := box11104_11_gram35_run0Rows.map Grid.ofRows
private theorem box11104_11_gram35_run0_eq : (box11104_11_gram31_right.bind (run row11104Orientation.signs 3 0x706360436031)) = box11104_11_gram35_run0 := by decide +kernel

private theorem box11104_11_gram35_run : box11104_11_gram31_right.bind (run row11104Orientation.signs 3 0x706360436031) = box11104_11_gram35_run0 :=
  box11104_11_gram35_run0_eq

private def box11104_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram35_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11104_11_gram35_left : Option (Grid 12) := box11104_11_gram35_leftRows.map Grid.ofRows
private theorem box11104_11_gram35_left_eq : splitChild? row11104Orientation.signs box11104_11_gram35_run0 0 0 3 4 (35326874886678) false = box11104_11_gram35_left := by decide +kernel

private def box11104_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram35_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11104_11_gram35_right : Option (Grid 12) := box11104_11_gram35_rightRows.map Grid.ofRows
private theorem box11104_11_gram35_right_eq : splitChild? row11104Orientation.signs box11104_11_gram35_run0 0 0 3 4 (35326874886678) true = box11104_11_gram35_right := by decide +kernel

private def box11104_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram35_left.bind (run row11104Orientation.signs 21 0x7521b59384937263954375439043903132402140b3979364916474637163516365439143614340317430))).map Grid.toRows)
private def box11104_11_gram36_run0 : Option (Grid 12) := box11104_11_gram36_run0Rows.map Grid.ofRows
private theorem box11104_11_gram36_run0_eq : (box11104_11_gram35_left.bind (run row11104Orientation.signs 21 0x7521b59384937263954375439043903132402140b3979364916474637163516365439143614340317430)) = box11104_11_gram36_run0 := by decide +kernel

private theorem box11104_11_gram36_run : box11104_11_gram35_left.bind (run row11104Orientation.signs 21 0x7521b59384937263954375439043903132402140b3979364916474637163516365439143614340317430) = box11104_11_gram36_run0 :=
  box11104_11_gram36_run0_eq

private def box11104_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram36_run0 0 0 3 6 (84969658062107) false).map Grid.toRows)
private def box11104_11_gram36_left : Option (Grid 12) := box11104_11_gram36_leftRows.map Grid.ofRows
private theorem box11104_11_gram36_left_eq : splitChild? row11104Orientation.signs box11104_11_gram36_run0 0 0 3 6 (84969658062107) false = box11104_11_gram36_left := by decide +kernel

private def box11104_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram36_run0 0 0 3 6 (84969658062107) true).map Grid.toRows)
private def box11104_11_gram36_right : Option (Grid 12) := box11104_11_gram36_rightRows.map Grid.ofRows
private theorem box11104_11_gram36_right_eq : splitChild? row11104Orientation.signs box11104_11_gram36_run0 0 0 3 6 (84969658062107) true = box11104_11_gram36_right := by decide +kernel

private def box11104_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram36_left.bind (run row11104Orientation.signs 32 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563426351638643824351436532326054ba75b8b4978493b483b57387637563653260318790326075baa7b9b397a764976493647463716370638643614360436031))).map Grid.toRows)
private def box11104_11_gram37_run0 : Option (Grid 12) := box11104_11_gram37_run0Rows.map Grid.ofRows
private theorem box11104_11_gram37_run0_eq : (box11104_11_gram36_left.bind (run row11104Orientation.signs 32 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563426351638643824351436532326054ba75b8b4978493b483b57387637563653260318790326075baa7b9b397a764976493647463716370638643614360436031)) = box11104_11_gram37_run0 := by decide +kernel

private def box11104_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram37_run0.bind (run row11104Orientation.signs 23 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563))).map Grid.toRows)
private def box11104_11_gram37_run32 : Option (Grid 12) := box11104_11_gram37_run32Rows.map Grid.ofRows
private theorem box11104_11_gram37_run32_eq : (box11104_11_gram37_run0.bind (run row11104Orientation.signs 23 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563)) = box11104_11_gram37_run32 := by decide +kernel

private theorem box11104_11_gram37_run : box11104_11_gram36_left.bind (run row11104Orientation.signs 55 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563426351638643824351436532326054ba75b8b4978493b483b57387637563653260318790326075baa7b9b397a764976493647463716370638643614360436031) = box11104_11_gram37_run32 :=
  run_from_eq row11104Orientation.signs 32 23 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563426351638643824351436532326054ba75b8b4978493b483b57387637563653260318790326075baa7b9b397a764976493647463716370638643614360436031 box11104_11_gram37_run0_eq (box11104_11_gram37_run32_eq)

def box11104_11_gram37 : Tree 12 := .close 55 0x42b7b476b685b2858254b483b5737263426365438243b34265327251213054ba75b8b28582543254b57387637563426351638643824351436532326054ba75b8b4978493b483b57387637563653260318790326075baa7b9b397a764976493647463716370638643614360436031
private theorem box11104_11_gram37_checked : box11104_11_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram37_run (by decide +kernel)

private def box11104_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram36_right.bind (run row11104Orientation.signs 32 0x60526571603151706130706350435062605254bab5736573504354ba75b8b497b483b57387637563516386436532326075a484938790a7b9b397976493647463546371637063614360436031))).map Grid.toRows)
private def box11104_11_gram38_run0 : Option (Grid 12) := box11104_11_gram38_run0Rows.map Grid.ofRows
private theorem box11104_11_gram38_run0_eq : (box11104_11_gram36_right.bind (run row11104Orientation.signs 32 0x60526571603151706130706350435062605254bab5736573504354ba75b8b497b483b57387637563516386436532326075a484938790a7b9b397976493647463546371637063614360436031)) = box11104_11_gram38_run0 := by decide +kernel

private def box11104_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram38_run0.bind (run row11104Orientation.signs 6 0x605265716031517061307063))).map Grid.toRows)
private def box11104_11_gram38_run32 : Option (Grid 12) := box11104_11_gram38_run32Rows.map Grid.ofRows
private theorem box11104_11_gram38_run32_eq : (box11104_11_gram38_run0.bind (run row11104Orientation.signs 6 0x605265716031517061307063)) = box11104_11_gram38_run32 := by decide +kernel

private theorem box11104_11_gram38_run : box11104_11_gram36_right.bind (run row11104Orientation.signs 38 0x60526571603151706130706350435062605254bab5736573504354ba75b8b497b483b57387637563516386436532326075a484938790a7b9b397976493647463546371637063614360436031) = box11104_11_gram38_run32 :=
  run_from_eq row11104Orientation.signs 32 6 0x60526571603151706130706350435062605254bab5736573504354ba75b8b497b483b57387637563516386436532326075a484938790a7b9b397976493647463546371637063614360436031 box11104_11_gram38_run0_eq (box11104_11_gram38_run32_eq)

def box11104_11_gram38 : Tree 12 := .close 38 0x60526571603151706130706350435062605254bab5736573504354ba75b8b497b483b57387637563516386436532326075a484938790a7b9b397976493647463546371637063614360436031
private theorem box11104_11_gram38_checked : box11104_11_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram38_run (by decide +kernel)

def box11104_11_gram36 : Tree 12 := .split 21 0x7521b59384937263954375439043903132402140b3979364916474637163516365439143614340317430 3 6 (84969658062107) box11104_11_gram37 box11104_11_gram38
private theorem box11104_11_gram36_checked : box11104_11_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram36_run box11104_11_gram36_left_eq box11104_11_gram36_right_eq box11104_11_gram37_checked box11104_11_gram38_checked

private def box11104_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram35_right.bind (run row11104Orientation.signs 21 0x327575a454a375637263756265325432a3413240a7b9a197a376a6749764746372637163403132407430))).map Grid.toRows)
private def box11104_11_gram39_run0 : Option (Grid 12) := box11104_11_gram39_run0Rows.map Grid.ofRows
private theorem box11104_11_gram39_run0_eq : (box11104_11_gram35_right.bind (run row11104Orientation.signs 21 0x327575a454a375637263756265325432a3413240a7b9a197a376a6749764746372637163403132407430)) = box11104_11_gram39_run0 := by decide +kernel

private theorem box11104_11_gram39_run : box11104_11_gram35_right.bind (run row11104Orientation.signs 21 0x327575a454a375637263756265325432a3413240a7b9a197a376a6749764746372637163403132407430) = box11104_11_gram39_run0 :=
  box11104_11_gram39_run0_eq

def box11104_11_gram39 : Tree 12 := .close 21 0x327575a454a375637263756265325432a3413240a7b9a197a376a6749764746372637163403132407430
private theorem box11104_11_gram39_checked : box11104_11_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram39_run (by decide +kernel)

def box11104_11_gram35 : Tree 12 := .split 3 0x706360436031 3 4 (35326874886678) box11104_11_gram36 box11104_11_gram39
private theorem box11104_11_gram35_checked : box11104_11_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram35_run box11104_11_gram35_left_eq box11104_11_gram35_right_eq box11104_11_gram36_checked box11104_11_gram39_checked

def box11104_11_gram31 : Tree 12 := .split 2 0x65434031 3 6 (79562959184197) box11104_11_gram32 box11104_11_gram35
private theorem box11104_11_gram31_checked : box11104_11_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram31_run box11104_11_gram31_left_eq box11104_11_gram31_right_eq box11104_11_gram32_checked box11104_11_gram35_checked

private def box11104_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram30_right.bind (run row11104Orientation.signs 11 0x54327561756265323240743072635163706360434031))).map Grid.toRows)
private def box11104_11_gram40_run0 : Option (Grid 12) := box11104_11_gram40_run0Rows.map Grid.ofRows
private theorem box11104_11_gram40_run0_eq : (box11104_11_gram30_right.bind (run row11104Orientation.signs 11 0x54327561756265323240743072635163706360434031)) = box11104_11_gram40_run0 := by decide +kernel

private theorem box11104_11_gram40_run : box11104_11_gram30_right.bind (run row11104Orientation.signs 11 0x54327561756265323240743072635163706360434031) = box11104_11_gram40_run0 :=
  box11104_11_gram40_run0_eq

private def box11104_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram40_run0 0 0 3 6 (79562959184197) false).map Grid.toRows)
private def box11104_11_gram40_left : Option (Grid 12) := box11104_11_gram40_leftRows.map Grid.ofRows
private theorem box11104_11_gram40_left_eq : splitChild? row11104Orientation.signs box11104_11_gram40_run0 0 0 3 6 (79562959184197) false = box11104_11_gram40_left := by decide +kernel

private def box11104_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram40_run0 0 0 3 6 (79562959184197) true).map Grid.toRows)
private def box11104_11_gram40_right : Option (Grid 12) := box11104_11_gram40_rightRows.map Grid.ofRows
private theorem box11104_11_gram40_right_eq : splitChild? row11104Orientation.signs box11104_11_gram40_run0 0 0 3 6 (79562959184197) true = box11104_11_gram40_right := by decide +kernel

private def box11104_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram40_left.bind (run row11104Orientation.signs 32 0x637575a4a76454a37563a653a37265325432a341a3765376a17575a4a2747563a653a25365325432a3413240a7b9a197a376a67497649164a25474635463726342637163516361436532))).map Grid.toRows)
private def box11104_11_gram41_run0 : Option (Grid 12) := box11104_11_gram41_run0Rows.map Grid.ofRows
private theorem box11104_11_gram41_run0_eq : (box11104_11_gram40_left.bind (run row11104Orientation.signs 32 0x637575a4a76454a37563a653a37265325432a341a3765376a17575a4a2747563a653a25365325432a3413240a7b9a197a376a67497649164a25474635463726342637163516361436532)) = box11104_11_gram41_run0 := by decide +kernel

private def box11104_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram41_run0.bind (run row11104Orientation.signs 5 0x637575a4a76454a37563))).map Grid.toRows)
private def box11104_11_gram41_run32 : Option (Grid 12) := box11104_11_gram41_run32Rows.map Grid.ofRows
private theorem box11104_11_gram41_run32_eq : (box11104_11_gram41_run0.bind (run row11104Orientation.signs 5 0x637575a4a76454a37563)) = box11104_11_gram41_run32 := by decide +kernel

private theorem box11104_11_gram41_run : box11104_11_gram40_left.bind (run row11104Orientation.signs 37 0x637575a4a76454a37563a653a37265325432a341a3765376a17575a4a2747563a653a25365325432a3413240a7b9a197a376a67497649164a25474635463726342637163516361436532) = box11104_11_gram41_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x637575a4a76454a37563a653a37265325432a341a3765376a17575a4a2747563a653a25365325432a3413240a7b9a197a376a67497649164a25474635463726342637163516361436532 box11104_11_gram41_run0_eq (box11104_11_gram41_run32_eq)

def box11104_11_gram41 : Tree 12 := .close 37 0x637575a4a76454a37563a653a37265325432a341a3765376a17575a4a2747563a653a25365325432a3413240a7b9a197a376a67497649164a25474635463726342637163516361436532
private theorem box11104_11_gram41_checked : box11104_11_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram41_run (by decide +kernel)

private def box11104_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram40_right.bind (run row11104Orientation.signs 32 0xa543a34254325376a375a275327575a4a76475637263a653a25365325432a3413240a7b9a197a376537675a4a67497649164a2547563746354634263716361436532))).map Grid.toRows)
private def box11104_11_gram42_run0 : Option (Grid 12) := box11104_11_gram42_run0Rows.map Grid.ofRows
private theorem box11104_11_gram42_run0_eq : (box11104_11_gram40_right.bind (run row11104Orientation.signs 32 0xa543a34254325376a375a275327575a4a76475637263a653a25365325432a3413240a7b9a197a376537675a4a67497649164a2547563746354634263716361436532)) = box11104_11_gram42_run0 := by decide +kernel

private def box11104_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram42_run0.bind (run row11104Orientation.signs 1 0xa543))).map Grid.toRows)
private def box11104_11_gram42_run32 : Option (Grid 12) := box11104_11_gram42_run32Rows.map Grid.ofRows
private theorem box11104_11_gram42_run32_eq : (box11104_11_gram42_run0.bind (run row11104Orientation.signs 1 0xa543)) = box11104_11_gram42_run32 := by decide +kernel

private theorem box11104_11_gram42_run : box11104_11_gram40_right.bind (run row11104Orientation.signs 33 0xa543a34254325376a375a275327575a4a76475637263a653a25365325432a3413240a7b9a197a376537675a4a67497649164a2547563746354634263716361436532) = box11104_11_gram42_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa543a34254325376a375a275327575a4a76475637263a653a25365325432a3413240a7b9a197a376537675a4a67497649164a2547563746354634263716361436532 box11104_11_gram42_run0_eq (box11104_11_gram42_run32_eq)

def box11104_11_gram42 : Tree 12 := .close 33 0xa543a34254325376a375a275327575a4a76475637263a653a25365325432a3413240a7b9a197a376537675a4a67497649164a2547563746354634263716361436532
private theorem box11104_11_gram42_checked : box11104_11_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram42_run (by decide +kernel)

def box11104_11_gram40 : Tree 12 := .split 11 0x54327561756265323240743072635163706360434031 3 6 (79562959184197) box11104_11_gram41 box11104_11_gram42
private theorem box11104_11_gram40_checked : box11104_11_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram40_run box11104_11_gram40_left_eq box11104_11_gram40_right_eq box11104_11_gram41_checked box11104_11_gram42_checked

def box11104_11_gram30 : Tree 12 := .split 0 0x0 3 4 (45157779368258) box11104_11_gram31 box11104_11_gram40
private theorem box11104_11_gram30_checked : box11104_11_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram30_run box11104_11_gram30_left_eq box11104_11_gram30_right_eq box11104_11_gram31_checked box11104_11_gram40_checked

private theorem box11104_11_gram43_run : box11104_11_gram29_right.bind (run row11104Orientation.signs 0 0x0) = box11104_11_gram29_right :=
  run_from_zero row11104Orientation.signs 0 box11104_11_gram29_right

private def box11104_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram29_right 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11104_11_gram43_left : Option (Grid 12) := box11104_11_gram43_leftRows.map Grid.ofRows
private theorem box11104_11_gram43_left_eq : splitChild? row11104Orientation.signs box11104_11_gram29_right 0 0 3 4 (45157779368258) false = box11104_11_gram43_left := by decide +kernel

private def box11104_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram29_right 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11104_11_gram43_right : Option (Grid 12) := box11104_11_gram43_rightRows.map Grid.ofRows
private theorem box11104_11_gram43_right_eq : splitChild? row11104Orientation.signs box11104_11_gram29_right 0 0 3 4 (45157779368258) true = box11104_11_gram43_right := by decide +kernel

private def box11104_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram43_left.bind (run row11104Orientation.signs 4 0x3240654390414031))).map Grid.toRows)
private def box11104_11_gram44_run0 : Option (Grid 12) := box11104_11_gram44_run0Rows.map Grid.ofRows
private theorem box11104_11_gram44_run0_eq : (box11104_11_gram43_left.bind (run row11104Orientation.signs 4 0x3240654390414031)) = box11104_11_gram44_run0 := by decide +kernel

private theorem box11104_11_gram44_run : box11104_11_gram43_left.bind (run row11104Orientation.signs 4 0x3240654390414031) = box11104_11_gram44_run0 :=
  box11104_11_gram44_run0_eq

private def box11104_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram44_run0 0 0 3 6 (101189754695837) false).map Grid.toRows)
private def box11104_11_gram44_left : Option (Grid 12) := box11104_11_gram44_leftRows.map Grid.ofRows
private theorem box11104_11_gram44_left_eq : splitChild? row11104Orientation.signs box11104_11_gram44_run0 0 0 3 6 (101189754695837) false = box11104_11_gram44_left := by decide +kernel

private def box11104_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram44_run0 0 0 3 6 (101189754695837) true).map Grid.toRows)
private def box11104_11_gram44_right : Option (Grid 12) := box11104_11_gram44_rightRows.map Grid.ofRows
private theorem box11104_11_gram44_right_eq : splitChild? row11104Orientation.signs box11104_11_gram44_run0 0 0 3 6 (101189754695837) true = box11104_11_gram44_right := by decide +kernel

private def box11104_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram44_left.bind (run row11104Orientation.signs 3 0x756293647263))).map Grid.toRows)
private def box11104_11_gram45_run0 : Option (Grid 12) := box11104_11_gram45_run0Rows.map Grid.ofRows
private theorem box11104_11_gram45_run0_eq : (box11104_11_gram44_left.bind (run row11104Orientation.signs 3 0x756293647263)) = box11104_11_gram45_run0 := by decide +kernel

private theorem box11104_11_gram45_run : box11104_11_gram44_left.bind (run row11104Orientation.signs 3 0x756293647263) = box11104_11_gram45_run0 :=
  box11104_11_gram45_run0_eq

private def box11104_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram45_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11104_11_gram45_left : Option (Grid 12) := box11104_11_gram45_leftRows.map Grid.ofRows
private theorem box11104_11_gram45_left_eq : splitChild? row11104Orientation.signs box11104_11_gram45_run0 0 0 3 4 (35326874886678) false = box11104_11_gram45_left := by decide +kernel

private def box11104_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram45_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11104_11_gram45_right : Option (Grid 12) := box11104_11_gram45_rightRows.map Grid.ofRows
private theorem box11104_11_gram45_right_eq : splitChild? row11104Orientation.signs box11104_11_gram45_run0 0 0 3 4 (35326874886678) true = box11104_11_gram45_right := by decide +kernel

private def box11104_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram45_left.bind (run row11104Orientation.signs 12 0x752121707263706372613240716351636543604374314031))).map Grid.toRows)
private def box11104_11_gram46_run0 : Option (Grid 12) := box11104_11_gram46_run0Rows.map Grid.ofRows
private theorem box11104_11_gram46_run0_eq : (box11104_11_gram45_left.bind (run row11104Orientation.signs 12 0x752121707263706372613240716351636543604374314031)) = box11104_11_gram46_run0 := by decide +kernel

private theorem box11104_11_gram46_run : box11104_11_gram45_left.bind (run row11104Orientation.signs 12 0x752121707263706372613240716351636543604374314031) = box11104_11_gram46_run0 :=
  box11104_11_gram46_run0_eq

private def box11104_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram46_run0 0 0 3 6 (95783055817927) false).map Grid.toRows)
private def box11104_11_gram46_left : Option (Grid 12) := box11104_11_gram46_leftRows.map Grid.ofRows
private theorem box11104_11_gram46_left_eq : splitChild? row11104Orientation.signs box11104_11_gram46_run0 0 0 3 6 (95783055817927) false = box11104_11_gram46_left := by decide +kernel

private def box11104_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram46_run0 0 0 3 6 (95783055817927) true).map Grid.toRows)
private def box11104_11_gram46_right : Option (Grid 12) := box11104_11_gram46_rightRows.map Grid.ofRows
private theorem box11104_11_gram46_right_eq : splitChild? row11104Orientation.signs box11104_11_gram46_run0 0 0 3 6 (95783055817927) true = box11104_11_gram46_right := by decide +kernel

private def box11104_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram46_left.bind (run row11104Orientation.signs 32 0x1053536250626532513265713251752151702170726032607063506260526573504354ba75b8876386438790b497b593b493849370639543904372616031b3979764936475637463716351636143))).map Grid.toRows)
private def box11104_11_gram47_run0 : Option (Grid 12) := box11104_11_gram47_run0Rows.map Grid.ofRows
private theorem box11104_11_gram47_run0_eq : (box11104_11_gram46_left.bind (run row11104Orientation.signs 32 0x1053536250626532513265713251752151702170726032607063506260526573504354ba75b8876386438790b497b593b493849370639543904372616031b3979764936475637463716351636143)) = box11104_11_gram47_run0 := by decide +kernel

private def box11104_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram47_run0.bind (run row11104Orientation.signs 7 0x1053536250626532513265713251))).map Grid.toRows)
private def box11104_11_gram47_run32 : Option (Grid 12) := box11104_11_gram47_run32Rows.map Grid.ofRows
private theorem box11104_11_gram47_run32_eq : (box11104_11_gram47_run0.bind (run row11104Orientation.signs 7 0x1053536250626532513265713251)) = box11104_11_gram47_run32 := by decide +kernel

private theorem box11104_11_gram47_run : box11104_11_gram46_left.bind (run row11104Orientation.signs 39 0x1053536250626532513265713251752151702170726032607063506260526573504354ba75b8876386438790b497b593b493849370639543904372616031b3979764936475637463716351636143) = box11104_11_gram47_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x1053536250626532513265713251752151702170726032607063506260526573504354ba75b8876386438790b497b593b493849370639543904372616031b3979764936475637463716351636143 box11104_11_gram47_run0_eq (box11104_11_gram47_run32_eq)

def box11104_11_gram47 : Tree 12 := .close 39 0x1053536250626532513265713251752151702170726032607063506260526573504354ba75b8876386438790b497b593b493849370639543904372616031b3979764936475637463716351636143
private theorem box11104_11_gram47_checked : box11104_11_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram47_run (by decide +kernel)

private def box11104_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram46_right.bind (run row11104Orientation.signs 32 0x706270527261725160315170217072607250713061307063506260526573504354ba75b8b5938763864395438790b497b49384939583b4839043b398b397976493647563746365436043))).map Grid.toRows)
private def box11104_11_gram48_run0 : Option (Grid 12) := box11104_11_gram48_run0Rows.map Grid.ofRows
private theorem box11104_11_gram48_run0_eq : (box11104_11_gram46_right.bind (run row11104Orientation.signs 32 0x706270527261725160315170217072607250713061307063506260526573504354ba75b8b5938763864395438790b497b49384939583b4839043b398b397976493647563746365436043)) = box11104_11_gram48_run0 := by decide +kernel

private def box11104_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram48_run0.bind (run row11104Orientation.signs 5 0x70627052726172516031))).map Grid.toRows)
private def box11104_11_gram48_run32 : Option (Grid 12) := box11104_11_gram48_run32Rows.map Grid.ofRows
private theorem box11104_11_gram48_run32_eq : (box11104_11_gram48_run0.bind (run row11104Orientation.signs 5 0x70627052726172516031)) = box11104_11_gram48_run32 := by decide +kernel

private theorem box11104_11_gram48_run : box11104_11_gram46_right.bind (run row11104Orientation.signs 37 0x706270527261725160315170217072607250713061307063506260526573504354ba75b8b5938763864395438790b497b49384939583b4839043b398b397976493647563746365436043) = box11104_11_gram48_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x706270527261725160315170217072607250713061307063506260526573504354ba75b8b5938763864395438790b497b49384939583b4839043b398b397976493647563746365436043 box11104_11_gram48_run0_eq (box11104_11_gram48_run32_eq)

def box11104_11_gram48 : Tree 12 := .close 37 0x706270527261725160315170217072607250713061307063506260526573504354ba75b8b5938763864395438790b497b49384939583b4839043b398b397976493647563746365436043
private theorem box11104_11_gram48_checked : box11104_11_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram48_run (by decide +kernel)

def box11104_11_gram46 : Tree 12 := .split 12 0x752121707263706372613240716351636543604374314031 3 6 (95783055817927) box11104_11_gram47 box11104_11_gram48
private theorem box11104_11_gram46_checked : box11104_11_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram46_run box11104_11_gram46_left_eq box11104_11_gram46_right_eq box11104_11_gram47_checked box11104_11_gram48_checked

private def box11104_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram45_right.bind (run row11104Orientation.signs 22 0x637575a454a37563746365325432a3417521a340324021407430a197a0979164516370636143904360434031))).map Grid.toRows)
private def box11104_11_gram49_run0 : Option (Grid 12) := box11104_11_gram49_run0Rows.map Grid.ofRows
private theorem box11104_11_gram49_run0_eq : (box11104_11_gram45_right.bind (run row11104Orientation.signs 22 0x637575a454a37563746365325432a3417521a340324021407430a197a0979164516370636143904360434031)) = box11104_11_gram49_run0 := by decide +kernel

private theorem box11104_11_gram49_run : box11104_11_gram45_right.bind (run row11104Orientation.signs 22 0x637575a454a37563746365325432a3417521a340324021407430a197a0979164516370636143904360434031) = box11104_11_gram49_run0 :=
  box11104_11_gram49_run0_eq

def box11104_11_gram49 : Tree 12 := .close 22 0x637575a454a37563746365325432a3417521a340324021407430a197a0979164516370636143904360434031
private theorem box11104_11_gram49_checked : box11104_11_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram49_run (by decide +kernel)

def box11104_11_gram45 : Tree 12 := .split 3 0x756293647263 3 4 (35326874886678) box11104_11_gram46 box11104_11_gram49
private theorem box11104_11_gram45_checked : box11104_11_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram45_run box11104_11_gram45_left_eq box11104_11_gram45_right_eq box11104_11_gram46_checked box11104_11_gram49_checked

private def box11104_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram44_right.bind (run row11104Orientation.signs 2 0x75627263))).map Grid.toRows)
private def box11104_11_gram50_run0 : Option (Grid 12) := box11104_11_gram50_run0Rows.map Grid.ofRows
private theorem box11104_11_gram50_run0_eq : (box11104_11_gram44_right.bind (run row11104Orientation.signs 2 0x75627263)) = box11104_11_gram50_run0 := by decide +kernel

private theorem box11104_11_gram50_run : box11104_11_gram44_right.bind (run row11104Orientation.signs 2 0x75627263) = box11104_11_gram50_run0 :=
  box11104_11_gram50_run0_eq

private def box11104_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram50_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11104_11_gram50_left : Option (Grid 12) := box11104_11_gram50_leftRows.map Grid.ofRows
private theorem box11104_11_gram50_left_eq : splitChild? row11104Orientation.signs box11104_11_gram50_run0 0 0 3 4 (35326874886678) false = box11104_11_gram50_left := by decide +kernel

private def box11104_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram50_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11104_11_gram50_right : Option (Grid 12) := box11104_11_gram50_rightRows.map Grid.ofRows
private theorem box11104_11_gram50_right_eq : splitChild? row11104Orientation.signs box11104_11_gram50_run0 0 0 3 4 (35326874886678) true = box11104_11_gram50_right := by decide +kernel

private def box11104_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram50_left.bind (run row11104Orientation.signs 25 0x54bab57375a454bab593b493b483b2737563954375613240a7b9b398b3979764936474637163516365436143a34174314031))).map Grid.toRows)
private def box11104_11_gram51_run0 : Option (Grid 12) := box11104_11_gram51_run0Rows.map Grid.ofRows
private theorem box11104_11_gram51_run0_eq : (box11104_11_gram50_left.bind (run row11104Orientation.signs 25 0x54bab57375a454bab593b493b483b2737563954375613240a7b9b398b3979764936474637163516365436143a34174314031)) = box11104_11_gram51_run0 := by decide +kernel

private theorem box11104_11_gram51_run : box11104_11_gram50_left.bind (run row11104Orientation.signs 25 0x54bab57375a454bab593b493b483b2737563954375613240a7b9b398b3979764936474637163516365436143a34174314031) = box11104_11_gram51_run0 :=
  box11104_11_gram51_run0_eq

private def box11104_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram51_run0 0 0 3 6 (106596453573747) false).map Grid.toRows)
private def box11104_11_gram51_left : Option (Grid 12) := box11104_11_gram51_leftRows.map Grid.ofRows
private theorem box11104_11_gram51_left_eq : splitChild? row11104Orientation.signs box11104_11_gram51_run0 0 0 3 6 (106596453573747) false = box11104_11_gram51_left := by decide +kernel

private def box11104_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram51_run0 0 0 3 6 (106596453573747) true).map Grid.toRows)
private def box11104_11_gram51_right : Option (Grid 12) := box11104_11_gram51_rightRows.map Grid.ofRows
private theorem box11104_11_gram51_right_eq : splitChild? row11104Orientation.signs box11104_11_gram51_run0 0 0 3 6 (106596453573747) true = box11104_11_gram51_right := by decide +kernel

private def box11104_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram51_left.bind (run row11104Orientation.signs 32 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b853b832548793b5737563b45386438790217054ba53b875a48493b673b5739043726154baa7b9b497b39775a497649364b5738763756374637263706361436043))).map Grid.toRows)
private def box11104_11_gram52_run0 : Option (Grid 12) := box11104_11_gram52_run0Rows.map Grid.ofRows
private theorem box11104_11_gram52_run0_eq : (box11104_11_gram51_left.bind (run row11104Orientation.signs 32 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b853b832548793b5737563b45386438790217054ba53b875a48493b673b5739043726154baa7b9b497b39775a497649364b5738763756374637263706361436043)) = box11104_11_gram52_run0 := by decide +kernel

private def box11104_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram52_run0.bind (run row11104Orientation.signs 18 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b8))).map Grid.toRows)
private def box11104_11_gram52_run32 : Option (Grid 12) := box11104_11_gram52_run32Rows.map Grid.ofRows
private theorem box11104_11_gram52_run32_eq : (box11104_11_gram52_run0.bind (run row11104Orientation.signs 18 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b8)) = box11104_11_gram52_run32 := by decide +kernel

private theorem box11104_11_gram52_run : box11104_11_gram51_left.bind (run row11104Orientation.signs 50 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b853b832548793b5737563b45386438790217054ba53b875a48493b673b5739043726154baa7b9b497b39775a497649364b5738763756374637263706361436043) = box11104_11_gram52_run32 :=
  run_from_eq row11104Orientation.signs 32 18 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b853b832548793b5737563b45386438790217054ba53b875a48493b673b5739043726154baa7b9b497b39775a497649364b5738763756374637263706361436043 box11104_11_gram52_run0_eq (box11104_11_gram52_run32_eq)

def box11104_11_gram52 : Tree 12 := .close 50 0x32b7b386b376b276b685b285826532657254b57365737563726382436532321054ba75b853b832548793b5737563b45386438790217054ba53b875a48493b673b5739043726154baa7b9b497b39775a497649364b5738763756374637263706361436043
private theorem box11104_11_gram52_checked : box11104_11_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram52_run (by decide +kernel)

private def box11104_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram51_right.bind (run row11104Orientation.signs 32 0xb172b162b132b26172612130321032b6b2a5a254b183b673a243217054bab398b497b397a397a376a674b27497649364b57375637463726381637163706365436043))).map Grid.toRows)
private def box11104_11_gram53_run0 : Option (Grid 12) := box11104_11_gram53_run0Rows.map Grid.ofRows
private theorem box11104_11_gram53_run0_eq : (box11104_11_gram51_right.bind (run row11104Orientation.signs 32 0xb172b162b132b26172612130321032b6b2a5a254b183b673a243217054bab398b497b397a397a376a674b27497649364b57375637463726381637163706365436043)) = box11104_11_gram53_run0 := by decide +kernel

private def box11104_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram53_run0.bind (run row11104Orientation.signs 1 0xb172))).map Grid.toRows)
private def box11104_11_gram53_run32 : Option (Grid 12) := box11104_11_gram53_run32Rows.map Grid.ofRows
private theorem box11104_11_gram53_run32_eq : (box11104_11_gram53_run0.bind (run row11104Orientation.signs 1 0xb172)) = box11104_11_gram53_run32 := by decide +kernel

private theorem box11104_11_gram53_run : box11104_11_gram51_right.bind (run row11104Orientation.signs 33 0xb172b162b132b26172612130321032b6b2a5a254b183b673a243217054bab398b497b397a397a376a674b27497649364b57375637463726381637163706365436043) = box11104_11_gram53_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xb172b162b132b26172612130321032b6b2a5a254b183b673a243217054bab398b497b397a397a376a674b27497649364b57375637463726381637163706365436043 box11104_11_gram53_run0_eq (box11104_11_gram53_run32_eq)

def box11104_11_gram53 : Tree 12 := .close 33 0xb172b162b132b26172612130321032b6b2a5a254b183b673a243217054bab398b497b397a397a376a674b27497649364b57375637463726381637163706365436043
private theorem box11104_11_gram53_checked : box11104_11_gram53.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram53_run (by decide +kernel)

def box11104_11_gram51 : Tree 12 := .split 25 0x54bab57375a454bab593b493b483b2737563954375613240a7b9b398b3979764936474637163516365436143a34174314031 3 6 (106596453573747) box11104_11_gram52 box11104_11_gram53
private theorem box11104_11_gram51_checked : box11104_11_gram51.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram51_run box11104_11_gram51_left_eq box11104_11_gram51_right_eq box11104_11_gram52_checked box11104_11_gram53_checked

private def box11104_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram50_right.bind (run row11104Orientation.signs 22 0x75a454a3756365325432a341752121703240a7b9a197a376a674976474635163706361436043743240313240))).map Grid.toRows)
private def box11104_11_gram54_run0 : Option (Grid 12) := box11104_11_gram54_run0Rows.map Grid.ofRows
private theorem box11104_11_gram54_run0_eq : (box11104_11_gram50_right.bind (run row11104Orientation.signs 22 0x75a454a3756365325432a341752121703240a7b9a197a376a674976474635163706361436043743240313240)) = box11104_11_gram54_run0 := by decide +kernel

private theorem box11104_11_gram54_run : box11104_11_gram50_right.bind (run row11104Orientation.signs 22 0x75a454a3756365325432a341752121703240a7b9a197a376a674976474635163706361436043743240313240) = box11104_11_gram54_run0 :=
  box11104_11_gram54_run0_eq

def box11104_11_gram54 : Tree 12 := .close 22 0x75a454a3756365325432a341752121703240a7b9a197a376a674976474635163706361436043743240313240
private theorem box11104_11_gram54_checked : box11104_11_gram54.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram54_run (by decide +kernel)

def box11104_11_gram50 : Tree 12 := .split 2 0x75627263 3 4 (35326874886678) box11104_11_gram51 box11104_11_gram54
private theorem box11104_11_gram50_checked : box11104_11_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram50_run box11104_11_gram50_left_eq box11104_11_gram50_right_eq box11104_11_gram51_checked box11104_11_gram54_checked

def box11104_11_gram44 : Tree 12 := .split 4 0x3240654390414031 3 6 (101189754695837) box11104_11_gram45 box11104_11_gram50
private theorem box11104_11_gram44_checked : box11104_11_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram44_run box11104_11_gram44_left_eq box11104_11_gram44_right_eq box11104_11_gram45_checked box11104_11_gram50_checked

private def box11104_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram43_right.bind (run row11104Orientation.signs 32 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062604274325432a341a34032407430a297a197a0979264a254b273756372634263706392439143904375626532603290413240b398936454637263654340313240))).map Grid.toRows)
private def box11104_11_gram55_run0 : Option (Grid 12) := box11104_11_gram55_run0Rows.map Grid.ofRows
private theorem box11104_11_gram55_run0_eq : (box11104_11_gram43_right.bind (run row11104Orientation.signs 32 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062604274325432a341a34032407430a297a197a0979264a254b273756372634263706392439143904375626532603290413240b398936454637263654340313240)) = box11104_11_gram55_run0 := by decide +kernel

private def box11104_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram55_run0.bind (run row11104Orientation.signs 21 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062))).map Grid.toRows)
private def box11104_11_gram55_run32 : Option (Grid 12) := box11104_11_gram55_run32Rows.map Grid.ofRows
private theorem box11104_11_gram55_run32_eq : (box11104_11_gram55_run0.bind (run row11104Orientation.signs 21 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062)) = box11104_11_gram55_run32 := by decide +kernel

private theorem box11104_11_gram55_run : box11104_11_gram43_right.bind (run row11104Orientation.signs 53 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062604274325432a341a34032407430a297a197a0979264a254b273756372634263706392439143904375626532603290413240b398936454637263654340313240) = box11104_11_gram55_run32 :=
  run_from_eq row11104Orientation.signs 32 21 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062604274325432a341a34032407430a297a197a0979264a254b273756372634263706392439143904375626532603290413240b398936454637263654340313240 box11104_11_gram55_run0_eq (box11104_11_gram55_run32_eq)

def box11104_11_gram55 : Tree 12 := .close 53 0xb372b342324072b9b297b4a5b2a542a554a3b573a243a372a732a340a09775a4b5937063a25395439062604274325432a341a34032407430a297a197a0979264a254b273756372634263706392439143904375626532603290413240b398936454637263654340313240
private theorem box11104_11_gram55_checked : box11104_11_gram55.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram55_run (by decide +kernel)

def box11104_11_gram43 : Tree 12 := .split 0 0x0 3 4 (45157779368258) box11104_11_gram44 box11104_11_gram55
private theorem box11104_11_gram43_checked : box11104_11_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram43_run box11104_11_gram43_left_eq box11104_11_gram43_right_eq box11104_11_gram44_checked box11104_11_gram55_checked

def box11104_11_gram29 : Tree 12 := .split 3 0x321021404031 3 6 (90376356940017) box11104_11_gram30 box11104_11_gram43
private theorem box11104_11_gram29_checked : box11104_11_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram29_run box11104_11_gram29_left_eq box11104_11_gram29_right_eq box11104_11_gram30_checked box11104_11_gram43_checked

private def box11104_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram28_right.bind (run row11104Orientation.signs 8 0x32404263324042639243324093644031))).map Grid.toRows)
private def box11104_11_gram56_run0 : Option (Grid 12) := box11104_11_gram56_run0Rows.map Grid.ofRows
private theorem box11104_11_gram56_run0_eq : (box11104_11_gram28_right.bind (run row11104Orientation.signs 8 0x32404263324042639243324093644031)) = box11104_11_gram56_run0 := by decide +kernel

private theorem box11104_11_gram56_run : box11104_11_gram28_right.bind (run row11104Orientation.signs 8 0x32404263324042639243324093644031) = box11104_11_gram56_run0 :=
  box11104_11_gram56_run0_eq

private def box11104_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram56_run0 0 0 3 6 (90376356940017) false).map Grid.toRows)
private def box11104_11_gram56_left : Option (Grid 12) := box11104_11_gram56_leftRows.map Grid.ofRows
private theorem box11104_11_gram56_left_eq : splitChild? row11104Orientation.signs box11104_11_gram56_run0 0 0 3 6 (90376356940017) false = box11104_11_gram56_left := by decide +kernel

private def box11104_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram56_run0 0 0 3 6 (90376356940017) true).map Grid.toRows)
private def box11104_11_gram56_right : Option (Grid 12) := box11104_11_gram56_rightRows.map Grid.ofRows
private theorem box11104_11_gram56_right_eq : splitChild? row11104Orientation.signs box11104_11_gram56_run0 0 0 3 6 (90376356940017) true = box11104_11_gram56_right := by decide +kernel

private def box11104_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram56_left.bind (run row11104Orientation.signs 4 0x9264a25454634263))).map Grid.toRows)
private def box11104_11_gram57_run0 : Option (Grid 12) := box11104_11_gram57_run0Rows.map Grid.ofRows
private theorem box11104_11_gram57_run0_eq : (box11104_11_gram56_left.bind (run row11104Orientation.signs 4 0x9264a25454634263)) = box11104_11_gram57_run0 := by decide +kernel

private theorem box11104_11_gram57_run : box11104_11_gram56_left.bind (run row11104Orientation.signs 4 0x9264a25454634263) = box11104_11_gram57_run0 :=
  box11104_11_gram57_run0_eq

private def box11104_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram57_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11104_11_gram57_left : Option (Grid 12) := box11104_11_gram57_leftRows.map Grid.ofRows
private theorem box11104_11_gram57_left_eq : splitChild? row11104Orientation.signs box11104_11_gram57_run0 0 0 3 4 (84481397294578) false = box11104_11_gram57_left := by decide +kernel

private def box11104_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram57_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11104_11_gram57_right : Option (Grid 12) := box11104_11_gram57_rightRows.map Grid.ofRows
private theorem box11104_11_gram57_right_eq : splitChild? row11104Orientation.signs box11104_11_gram57_run0 0 0 3 4 (84481397294578) true = box11104_11_gram57_right := by decide +kernel

private def box11104_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram57_left.bind (run row11104Orientation.signs 32 0xa25454a342a3a253a243a372a342543272617263a253a2432143a372a342a732324072634263a253a341a3403240a197a09742639143904393629062603240313240))).map Grid.toRows)
private def box11104_11_gram58_run0 : Option (Grid 12) := box11104_11_gram58_run0Rows.map Grid.ofRows
private theorem box11104_11_gram58_run0_eq : (box11104_11_gram57_left.bind (run row11104Orientation.signs 32 0xa25454a342a3a253a243a372a342543272617263a253a2432143a372a342a732324072634263a253a341a3403240a197a09742639143904393629062603240313240)) = box11104_11_gram58_run0 := by decide +kernel

private def box11104_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram58_run0.bind (run row11104Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11104_11_gram58_run32 : Option (Grid 12) := box11104_11_gram58_run32Rows.map Grid.ofRows
private theorem box11104_11_gram58_run32_eq : (box11104_11_gram58_run0.bind (run row11104Orientation.signs 1 0xa254)) = box11104_11_gram58_run32 := by decide +kernel

private theorem box11104_11_gram58_run : box11104_11_gram57_left.bind (run row11104Orientation.signs 33 0xa25454a342a3a253a243a372a342543272617263a253a2432143a372a342a732324072634263a253a341a3403240a197a09742639143904393629062603240313240) = box11104_11_gram58_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa25454a342a3a253a243a372a342543272617263a253a2432143a372a342a732324072634263a253a341a3403240a197a09742639143904393629062603240313240 box11104_11_gram58_run0_eq (box11104_11_gram58_run32_eq)

def box11104_11_gram58 : Tree 12 := .close 33 0xa25454a342a3a253a243a372a342543272617263a253a2432143a372a342a732324072634263a253a341a3403240a197a09742639143904393629062603240313240
private theorem box11104_11_gram58_checked : box11104_11_gram58.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram58_run (by decide +kernel)

private def box11104_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram57_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_11_gram59_run0 : Option (Grid 12) := box11104_11_gram59_run0Rows.map Grid.ofRows
private theorem box11104_11_gram59_run0_eq : (box11104_11_gram57_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_11_gram59_run0 := by decide +kernel

private theorem box11104_11_gram59_run : box11104_11_gram57_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_11_gram59_run0 :=
  box11104_11_gram59_run0_eq

def box11104_11_gram59 : Tree 12 := .close 3 0x432032644031
private theorem box11104_11_gram59_checked : box11104_11_gram59.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram59_run (by decide +kernel)

def box11104_11_gram57 : Tree 12 := .split 4 0x9264a25454634263 3 4 (84481397294578) box11104_11_gram58 box11104_11_gram59
private theorem box11104_11_gram57_checked : box11104_11_gram57.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram57_run box11104_11_gram57_left_eq box11104_11_gram57_right_eq box11104_11_gram58_checked box11104_11_gram59_checked

private def box11104_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram56_right.bind (run row11104Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11104_11_gram60_run0 : Option (Grid 12) := box11104_11_gram60_run0Rows.map Grid.ofRows
private theorem box11104_11_gram60_run0_eq : (box11104_11_gram56_right.bind (run row11104Orientation.signs 4 0x3120326421434362)) = box11104_11_gram60_run0 := by decide +kernel

private theorem box11104_11_gram60_run : box11104_11_gram56_right.bind (run row11104Orientation.signs 4 0x3120326421434362) = box11104_11_gram60_run0 :=
  box11104_11_gram60_run0_eq

def box11104_11_gram60 : Tree 12 := .close 4 0x3120326421434362
private theorem box11104_11_gram60_checked : box11104_11_gram60.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram60_run (by decide +kernel)

def box11104_11_gram56 : Tree 12 := .split 8 0x32404263324042639243324093644031 3 6 (90376356940017) box11104_11_gram57 box11104_11_gram60
private theorem box11104_11_gram56_checked : box11104_11_gram56.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram56_run box11104_11_gram56_left_eq box11104_11_gram56_right_eq box11104_11_gram57_checked box11104_11_gram60_checked

def box11104_11_gram28 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11104_11_gram29 box11104_11_gram56
theorem box11104_11_gram28_checked : box11104_11_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram28_run box11104_11_gram28_left_eq box11104_11_gram28_right_eq box11104_11_gram29_checked box11104_11_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
