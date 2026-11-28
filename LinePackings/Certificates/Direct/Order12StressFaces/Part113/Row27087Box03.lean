module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27087_3_start : Option (Grid 12) := box27087_3_startRows.map Grid.ofRows
private theorem box27087_3_start_eq : (some (angleStart row27087Pattern row27087Cuts (204896190859312, 205265626766245))) = box27087_3_start := by decide +kernel

private def box27087_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_start.bind (run row27087Orientation.signs 12 0xa2534210321070915021215050212150a573a04361529041))).map Grid.toRows)
private def box27087_3_gram0_run0 : Option (Grid 12) := box27087_3_gram0_run0Rows.map Grid.ofRows
private theorem box27087_3_gram0_run0_eq : (box27087_3_start.bind (run row27087Orientation.signs 12 0xa2534210321070915021215050212150a573a04361529041)) = box27087_3_gram0_run0 := by decide +kernel

private theorem box27087_3_gram0_run : box27087_3_start.bind (run row27087Orientation.signs 12 0xa2534210321070915021215050212150a573a04361529041) = box27087_3_gram0_run0 :=
  box27087_3_gram0_run0_eq

private def box27087_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram0_run0 0 0 3 7 (111046945961443) false).map Grid.toRows)
private def box27087_3_gram0_left : Option (Grid 12) := box27087_3_gram0_leftRows.map Grid.ofRows
private theorem box27087_3_gram0_left_eq : splitChild? row27087Orientation.signs box27087_3_gram0_run0 0 0 3 7 (111046945961443) false = box27087_3_gram0_left := by decide +kernel

private def box27087_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram0_run0 0 0 3 7 (111046945961443) true).map Grid.toRows)
private def box27087_3_gram0_right : Option (Grid 12) := box27087_3_gram0_rightRows.map Grid.ofRows
private theorem box27087_3_gram0_right_eq : splitChild? row27087Orientation.signs box27087_3_gram0_run0 0 0 3 7 (111046945961443) true = box27087_3_gram0_right := by decide +kernel

private theorem box27087_3_gram1_run : box27087_3_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_3_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_3_gram0_left

private def box27087_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram0_left 0 0 0 7 (109305672678338) false).map Grid.toRows)
private def box27087_3_gram1_left : Option (Grid 12) := box27087_3_gram1_leftRows.map Grid.ofRows
private theorem box27087_3_gram1_left_eq : splitChild? row27087Orientation.signs box27087_3_gram0_left 0 0 0 7 (109305672678338) false = box27087_3_gram1_left := by decide +kernel

private def box27087_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram0_left 0 0 0 7 (109305672678338) true).map Grid.toRows)
private def box27087_3_gram1_right : Option (Grid 12) := box27087_3_gram1_rightRows.map Grid.ofRows
private theorem box27087_3_gram1_right_eq : splitChild? row27087Orientation.signs box27087_3_gram0_left 0 0 0 7 (109305672678338) true = box27087_3_gram1_right := by decide +kernel

private theorem box27087_3_gram2_run : box27087_3_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_3_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_3_gram1_left

private def box27087_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram1_left 0 0 3 7 (63937605559042) false).map Grid.toRows)
private def box27087_3_gram2_left : Option (Grid 12) := box27087_3_gram2_leftRows.map Grid.ofRows
private theorem box27087_3_gram2_left_eq : splitChild? row27087Orientation.signs box27087_3_gram1_left 0 0 3 7 (63937605559042) false = box27087_3_gram2_left := by decide +kernel

private def box27087_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram1_left 0 0 3 7 (63937605559042) true).map Grid.toRows)
private def box27087_3_gram2_right : Option (Grid 12) := box27087_3_gram2_rightRows.map Grid.ofRows
private theorem box27087_3_gram2_right_eq : splitChild? row27087Orientation.signs box27087_3_gram1_left 0 0 3 7 (63937605559042) true = box27087_3_gram2_right := by decide +kernel

private def box27087_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27087_3_gram3_run0 : Option (Grid 12) := box27087_3_gram3_run0Rows.map Grid.ofRows
private theorem box27087_3_gram3_run0_eq : (box27087_3_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7)) = box27087_3_gram3_run0 := by decide +kernel

private theorem box27087_3_gram3_run : box27087_3_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7) = box27087_3_gram3_run0 :=
  box27087_3_gram3_run0_eq

def box27087_3_gram3 : Tree 12 := .close 2 0x312032a7
private theorem box27087_3_gram3_checked : box27087_3_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_3_gram3_run (by decide +kernel)

private theorem box27087_3_gram4_run : box27087_3_gram2_right.bind (run row27087Orientation.signs 0 0x0) = box27087_3_gram2_right :=
  run_from_zero row27087Orientation.signs 0 box27087_3_gram2_right

private def box27087_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram2_right 0 0 0 7 (63066968917490) false).map Grid.toRows)
private def box27087_3_gram4_left : Option (Grid 12) := box27087_3_gram4_leftRows.map Grid.ofRows
private theorem box27087_3_gram4_left_eq : splitChild? row27087Orientation.signs box27087_3_gram2_right 0 0 0 7 (63066968917490) false = box27087_3_gram4_left := by decide +kernel

private def box27087_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram2_right 0 0 0 7 (63066968917490) true).map Grid.toRows)
private def box27087_3_gram4_right : Option (Grid 12) := box27087_3_gram4_rightRows.map Grid.ofRows
private theorem box27087_3_gram4_right_eq : splitChild? row27087Orientation.signs box27087_3_gram2_right 0 0 0 7 (63066968917490) true = box27087_3_gram4_right := by decide +kernel

private def box27087_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_3_gram5_run0 : Option (Grid 12) := box27087_3_gram5_run0Rows.map Grid.ofRows
private theorem box27087_3_gram5_run0_eq : (box27087_3_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_3_gram5_run0 := by decide +kernel

private theorem box27087_3_gram5_run : box27087_3_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_3_gram5_run0 :=
  box27087_3_gram5_run0_eq

def box27087_3_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_3_gram5_checked : box27087_3_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_3_gram5_run (by decide +kernel)

private def box27087_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram4_right.bind (run row27087Orientation.signs 25 0xa0747043a072703274a03240743032a770a3a073a253a0727042427032707340321042a7423174a042a02130a07232707430))).map Grid.toRows)
private def box27087_3_gram6_run0 : Option (Grid 12) := box27087_3_gram6_run0Rows.map Grid.ofRows
private theorem box27087_3_gram6_run0_eq : (box27087_3_gram4_right.bind (run row27087Orientation.signs 25 0xa0747043a072703274a03240743032a770a3a073a253a0727042427032707340321042a7423174a042a02130a07232707430)) = box27087_3_gram6_run0 := by decide +kernel

private theorem box27087_3_gram6_run : box27087_3_gram4_right.bind (run row27087Orientation.signs 25 0xa0747043a072703274a03240743032a770a3a073a253a0727042427032707340321042a7423174a042a02130a07232707430) = box27087_3_gram6_run0 :=
  box27087_3_gram6_run0_eq

def box27087_3_gram6 : Tree 12 := .close 25 0xa0747043a072703274a03240743032a770a3a073a253a0727042427032707340321042a7423174a042a02130a07232707430
private theorem box27087_3_gram6_checked : box27087_3_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27087_3_gram6_run (by decide +kernel)

def box27087_3_gram4 : Tree 12 := .split 0 0x0 0 7 (63066968917490) box27087_3_gram5 box27087_3_gram6
private theorem box27087_3_gram4_checked : box27087_3_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_3_gram4_run box27087_3_gram4_left_eq box27087_3_gram4_right_eq box27087_3_gram5_checked box27087_3_gram6_checked

def box27087_3_gram2 : Tree 12 := .split 0 0x0 3 7 (63937605559042) box27087_3_gram3 box27087_3_gram4
private theorem box27087_3_gram2_checked : box27087_3_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_3_gram2_run box27087_3_gram2_left_eq box27087_3_gram2_right_eq box27087_3_gram3_checked box27087_3_gram4_checked

private def box27087_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram1_right.bind (run row27087Orientation.signs 32 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530508780a37083a253a072a530321080a37083a0722150508785a380a37083a253a072a53080a37083a07280a37083a0727091713080a38073a072709197407130))).map Grid.toRows)
private def box27087_3_gram7_run0 : Option (Grid 12) := box27087_3_gram7_run0Rows.map Grid.ofRows
private theorem box27087_3_gram7_run0_eq : (box27087_3_gram1_right.bind (run row27087Orientation.signs 32 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530508780a37083a253a072a530321080a37083a0722150508785a380a37083a253a072a53080a37083a07280a37083a0727091713080a38073a072709197407130)) = box27087_3_gram7_run0 := by decide +kernel

private def box27087_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram7_run0.bind (run row27087Orientation.signs 32 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530))).map Grid.toRows)
private def box27087_3_gram7_run32 : Option (Grid 12) := box27087_3_gram7_run32Rows.map Grid.ofRows
private theorem box27087_3_gram7_run32_eq : (box27087_3_gram7_run0.bind (run row27087Orientation.signs 32 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530)) = box27087_3_gram7_run32 := by decide +kernel

private def box27087_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram7_run32.bind (run row27087Orientation.signs 17 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073))).map Grid.toRows)
private def box27087_3_gram7_run64 : Option (Grid 12) := box27087_3_gram7_run64Rows.map Grid.ofRows
private theorem box27087_3_gram7_run64_eq : (box27087_3_gram7_run32.bind (run row27087Orientation.signs 17 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073)) = box27087_3_gram7_run64 := by decide +kernel

private theorem box27087_3_gram7_run : box27087_3_gram1_right.bind (run row27087Orientation.signs 81 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530508780a37083a253a072a530321080a37083a0722150508785a380a37083a253a072a53080a37083a07280a37083a0727091713080a38073a072709197407130) = box27087_3_gram7_run64 :=
  run_from_eq row27087Orientation.signs 32 49 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530508780a37083a253a072a530321080a37083a0722150508785a380a37083a253a072a53080a37083a07280a37083a0727091713080a38073a072709197407130 box27087_3_gram7_run0_eq (run_from_eq row27087Orientation.signs 32 17 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530 box27087_3_gram7_run32_eq (box27087_3_gram7_run64_eq))

def box27087_3_gram7 : Tree 12 := .close 81 0xa073a372a07270323270732032a77083a273a2538043a53284a07380327070838073a253804384a073803270a530508780a3708380738043a07284a0738080a370838073a2538043a07284a07380a530321080a37083a253a072218082703270a530508780a37083a253a072a530321080a37083a0722150508785a380a37083a253a072a53080a37083a07280a37083a0727091713080a38073a072709197407130
private theorem box27087_3_gram7_checked : box27087_3_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27087_3_gram7_run (by decide +kernel)

def box27087_3_gram1 : Tree 12 := .split 0 0x0 0 7 (109305672678338) box27087_3_gram2 box27087_3_gram7
private theorem box27087_3_gram1_checked : box27087_3_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_3_gram1_run box27087_3_gram1_left_eq box27087_3_gram1_right_eq box27087_3_gram2_checked box27087_3_gram7_checked

private def box27087_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram0_right.bind (run row27087Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27087_3_gram8_run0 : Option (Grid 12) := box27087_3_gram8_run0Rows.map Grid.ofRows
private theorem box27087_3_gram8_run0_eq : (box27087_3_gram0_right.bind (run row27087Orientation.signs 1 0x7043)) = box27087_3_gram8_run0 := by decide +kernel

private theorem box27087_3_gram8_run : box27087_3_gram0_right.bind (run row27087Orientation.signs 1 0x7043) = box27087_3_gram8_run0 :=
  box27087_3_gram8_run0_eq

private def box27087_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram8_run0 0 0 0 7 (114927124911500) false).map Grid.toRows)
private def box27087_3_gram8_left : Option (Grid 12) := box27087_3_gram8_leftRows.map Grid.ofRows
private theorem box27087_3_gram8_left_eq : splitChild? row27087Orientation.signs box27087_3_gram8_run0 0 0 0 7 (114927124911500) false = box27087_3_gram8_left := by decide +kernel

private def box27087_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram8_run0 0 0 0 7 (114927124911500) true).map Grid.toRows)
private def box27087_3_gram8_right : Option (Grid 12) := box27087_3_gram8_rightRows.map Grid.ofRows
private theorem box27087_3_gram8_right_eq : splitChild? row27087Orientation.signs box27087_3_gram8_run0 0 0 0 7 (114927124911500) true = box27087_3_gram8_right := by decide +kernel

private def box27087_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram8_left.bind (run row27087Orientation.signs 28 0xa041a140a130a072703232703210703221303210327021303210703232702130321070323270213032107032924142312130321021303270))).map Grid.toRows)
private def box27087_3_gram9_run0 : Option (Grid 12) := box27087_3_gram9_run0Rows.map Grid.ofRows
private theorem box27087_3_gram9_run0_eq : (box27087_3_gram8_left.bind (run row27087Orientation.signs 28 0xa041a140a130a072703232703210703221303210327021303210703232702130321070323270213032107032924142312130321021303270)) = box27087_3_gram9_run0 := by decide +kernel

private theorem box27087_3_gram9_run : box27087_3_gram8_left.bind (run row27087Orientation.signs 28 0xa041a140a130a072703232703210703221303210327021303210703232702130321070323270213032107032924142312130321021303270) = box27087_3_gram9_run0 :=
  box27087_3_gram9_run0_eq

private def box27087_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram9_run0 0 0 0 7 (80994633927891) false).map Grid.toRows)
private def box27087_3_gram9_left : Option (Grid 12) := box27087_3_gram9_leftRows.map Grid.ofRows
private theorem box27087_3_gram9_left_eq : splitChild? row27087Orientation.signs box27087_3_gram9_run0 0 0 0 7 (80994633927891) false = box27087_3_gram9_left := by decide +kernel

private def box27087_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram9_run0 0 0 0 7 (80994633927891) true).map Grid.toRows)
private def box27087_3_gram9_right : Option (Grid 12) := box27087_3_gram9_rightRows.map Grid.ofRows
private theorem box27087_3_gram9_right_eq : splitChild? row27087Orientation.signs box27087_3_gram9_run0 0 0 0 7 (80994633927891) true = box27087_3_gram9_right := by decide +kernel

private def box27087_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram9_left.bind (run row27087Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27087_3_gram10_run0 : Option (Grid 12) := box27087_3_gram10_run0Rows.map Grid.ofRows
private theorem box27087_3_gram10_run0_eq : (box27087_3_gram9_left.bind (run row27087Orientation.signs 4 0x7320321021303270)) = box27087_3_gram10_run0 := by decide +kernel

private theorem box27087_3_gram10_run : box27087_3_gram9_left.bind (run row27087Orientation.signs 4 0x7320321021303270) = box27087_3_gram10_run0 :=
  box27087_3_gram10_run0_eq

def box27087_3_gram10 : Tree 12 := .close 4 0x7320321021303270
private theorem box27087_3_gram10_checked : box27087_3_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_3_gram10_run (by decide +kernel)

private def box27087_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram9_right.bind (run row27087Orientation.signs 32 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321502154a08470a54021305410321050a35321502121306320321042a7605274a054a0a340a140a5302130541080a350a3a0725321502132709740734074302130))).map Grid.toRows)
private def box27087_3_gram11_run0 : Option (Grid 12) := box27087_3_gram11_run0Rows.map Grid.ofRows
private theorem box27087_3_gram11_run0_eq : (box27087_3_gram9_right.bind (run row27087Orientation.signs 32 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321502154a08470a54021305410321050a35321502121306320321042a7605274a054a0a340a140a5302130541080a350a3a0725321502132709740734074302130)) = box27087_3_gram11_run0 := by decide +kernel

private def box27087_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram11_run0.bind (run row27087Orientation.signs 32 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321))).map Grid.toRows)
private def box27087_3_gram11_run32 : Option (Grid 12) := box27087_3_gram11_run32Rows.map Grid.ofRows
private theorem box27087_3_gram11_run32_eq : (box27087_3_gram11_run0.bind (run row27087Orientation.signs 32 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321)) = box27087_3_gram11_run32 := by decide +kernel

private def box27087_3_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram11_run32.bind (run row27087Orientation.signs 11 0x65a38143635265a36352321065a3635242315321a540))).map Grid.toRows)
private def box27087_3_gram11_run64 : Option (Grid 12) := box27087_3_gram11_run64Rows.map Grid.ofRows
private theorem box27087_3_gram11_run64_eq : (box27087_3_gram11_run32.bind (run row27087Orientation.signs 11 0x65a38143635265a36352321065a3635242315321a540)) = box27087_3_gram11_run64 := by decide +kernel

private theorem box27087_3_gram11_run : box27087_3_gram9_right.bind (run row27087Orientation.signs 75 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321502154a08470a54021305410321050a35321502121306320321042a7605274a054a0a340a140a5302130541080a350a3a0725321502132709740734074302130) = box27087_3_gram11_run64 :=
  run_from_eq row27087Orientation.signs 32 43 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321502154a08470a54021305410321050a35321502121306320321042a7605274a054a0a340a140a5302130541080a350a3a0725321502132709740734074302130 box27087_3_gram11_run0_eq (run_from_eq row27087Orientation.signs 32 11 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321 box27087_3_gram11_run32_eq (box27087_3_gram11_run64_eq))

private def box27087_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram11_run64 0 0 3 7 (136977512733974) false).map Grid.toRows)
private def box27087_3_gram11_left : Option (Grid 12) := box27087_3_gram11_leftRows.map Grid.ofRows
private theorem box27087_3_gram11_left_eq : splitChild? row27087Orientation.signs box27087_3_gram11_run64 0 0 3 7 (136977512733974) false = box27087_3_gram11_left := by decide +kernel

private def box27087_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram11_run64 0 0 3 7 (136977512733974) true).map Grid.toRows)
private def box27087_3_gram11_right : Option (Grid 12) := box27087_3_gram11_rightRows.map Grid.ofRows
private theorem box27087_3_gram11_right_eq : splitChild? row27087Orientation.signs box27087_3_gram11_run64 0 0 3 7 (136977512733974) true = box27087_3_gram11_right := by decide +kernel

private def box27087_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram11_left.bind (run row27087Orientation.signs 28 0x80628032869182919261962186a0612061a892a660a496716471862161a886a28672764292816471762161a3827376536352a98197817130))).map Grid.toRows)
private def box27087_3_gram12_run0 : Option (Grid 12) := box27087_3_gram12_run0Rows.map Grid.ofRows
private theorem box27087_3_gram12_run0_eq : (box27087_3_gram11_left.bind (run row27087Orientation.signs 28 0x80628032869182919261962186a0612061a892a660a496716471862161a886a28672764292816471762161a3827376536352a98197817130)) = box27087_3_gram12_run0 := by decide +kernel

private theorem box27087_3_gram12_run : box27087_3_gram11_left.bind (run row27087Orientation.signs 28 0x80628032869182919261962186a0612061a892a660a496716471862161a886a28672764292816471762161a3827376536352a98197817130) = box27087_3_gram12_run0 :=
  box27087_3_gram12_run0_eq

def box27087_3_gram12 : Tree 12 := .close 28 0x80628032869182919261962186a0612061a892a660a496716471862161a886a28672764292816471762161a3827376536352a98197817130
private theorem box27087_3_gram12_checked : box27087_3_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_3_gram12_run (by decide +kernel)

private def box27087_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram11_right.bind (run row27087Orientation.signs 23 0x926196212130619792b6b265617465a361a3a5736372764276919781928196716471827176213270714074307130))).map Grid.toRows)
private def box27087_3_gram13_run0 : Option (Grid 12) := box27087_3_gram13_run0Rows.map Grid.ofRows
private theorem box27087_3_gram13_run0_eq : (box27087_3_gram11_right.bind (run row27087Orientation.signs 23 0x926196212130619792b6b265617465a361a3a5736372764276919781928196716471827176213270714074307130)) = box27087_3_gram13_run0 := by decide +kernel

private theorem box27087_3_gram13_run : box27087_3_gram11_right.bind (run row27087Orientation.signs 23 0x926196212130619792b6b265617465a361a3a5736372764276919781928196716471827176213270714074307130) = box27087_3_gram13_run0 :=
  box27087_3_gram13_run0_eq

def box27087_3_gram13 : Tree 12 := .close 23 0x926196212130619792b6b265617465a361a3a5736372764276919781928196716471827176213270714074307130
private theorem box27087_3_gram13_checked : box27087_3_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27087_3_gram13_run (by decide +kernel)

def box27087_3_gram11 : Tree 12 := .split 75 0x65a38143635265a36352321065a3635242315321a54021305410321065a361a350a37653a25363525321502184a054a0a54021305410321065a3635265a363525321502154a0a54021305410321065a350a363525321502154a08470a54021305410321050a35321502121306320321042a7605274a054a0a340a140a5302130541080a350a3a0725321502132709740734074302130 3 7 (136977512733974) box27087_3_gram12 box27087_3_gram13
private theorem box27087_3_gram11_checked : box27087_3_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27087_3_gram11_run box27087_3_gram11_left_eq box27087_3_gram11_right_eq box27087_3_gram12_checked box27087_3_gram13_checked

def box27087_3_gram9 : Tree 12 := .split 28 0xa041a140a130a072703232703210703221303210327021303210703232702130321070323270213032107032924142312130321021303270 0 7 (80994633927891) box27087_3_gram10 box27087_3_gram11
private theorem box27087_3_gram9_checked : box27087_3_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27087_3_gram9_run box27087_3_gram9_left_eq box27087_3_gram9_right_eq box27087_3_gram10_checked box27087_3_gram11_checked

private def box27087_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram8_right.bind (run row27087Orientation.signs 7 0x84a080a3a0726072709197407130))).map Grid.toRows)
private def box27087_3_gram14_run0 : Option (Grid 12) := box27087_3_gram14_run0Rows.map Grid.ofRows
private theorem box27087_3_gram14_run0_eq : (box27087_3_gram8_right.bind (run row27087Orientation.signs 7 0x84a080a3a0726072709197407130)) = box27087_3_gram14_run0 := by decide +kernel

private theorem box27087_3_gram14_run : box27087_3_gram8_right.bind (run row27087Orientation.signs 7 0x84a080a3a0726072709197407130) = box27087_3_gram14_run0 :=
  box27087_3_gram14_run0_eq

private def box27087_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram14_run0 0 0 0 7 (155092619434496) false).map Grid.toRows)
private def box27087_3_gram14_left : Option (Grid 12) := box27087_3_gram14_leftRows.map Grid.ofRows
private theorem box27087_3_gram14_left_eq : splitChild? row27087Orientation.signs box27087_3_gram14_run0 0 0 0 7 (155092619434496) false = box27087_3_gram14_left := by decide +kernel

private def box27087_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram14_run0 0 0 0 7 (155092619434496) true).map Grid.toRows)
private def box27087_3_gram14_right : Option (Grid 12) := box27087_3_gram14_rightRows.map Grid.ofRows
private theorem box27087_3_gram14_right_eq : splitChild? row27087Orientation.signs box27087_3_gram14_run0 0 0 0 7 (155092619434496) true = box27087_3_gram14_right := by decide +kernel

private def box27087_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram14_left.bind (run row27087Orientation.signs 32 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a2538043a57184a074a0a340a14032108043a072a04184a021808270a174a253804384a074a03210a04121808270a530a13092875087a17480a3a072978174307130))).map Grid.toRows)
private def box27087_3_gram15_run0 : Option (Grid 12) := box27087_3_gram15_run0Rows.map Grid.ofRows
private theorem box27087_3_gram15_run0_eq : (box27087_3_gram14_left.bind (run row27087Orientation.signs 32 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a2538043a57184a074a0a340a14032108043a072a04184a021808270a174a253804384a074a03210a04121808270a530a13092875087a17480a3a072978174307130)) = box27087_3_gram15_run0 := by decide +kernel

private def box27087_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram15_run0.bind (run row27087Orientation.signs 16 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a253))).map Grid.toRows)
private def box27087_3_gram15_run32 : Option (Grid 12) := box27087_3_gram15_run32Rows.map Grid.ofRows
private theorem box27087_3_gram15_run32_eq : (box27087_3_gram15_run0.bind (run row27087Orientation.signs 16 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a253)) = box27087_3_gram15_run32 := by decide +kernel

private theorem box27087_3_gram15_run : box27087_3_gram14_left.bind (run row27087Orientation.signs 48 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a2538043a57184a074a0a340a14032108043a072a04184a021808270a174a253804384a074a03210a04121808270a530a13092875087a17480a3a072978174307130) = box27087_3_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 16 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a2538043a57184a074a0a340a14032108043a072a04184a021808270a174a253804384a074a03210a04121808270a530a13092875087a17480a3a072978174307130 box27087_3_gram15_run0_eq (box27087_3_gram15_run32_eq)

private def box27087_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram15_run32 0 0 3 7 (145819237403848) false).map Grid.toRows)
private def box27087_3_gram15_left : Option (Grid 12) := box27087_3_gram15_leftRows.map Grid.ofRows
private theorem box27087_3_gram15_left_eq : splitChild? row27087Orientation.signs box27087_3_gram15_run32 0 0 3 7 (145819237403848) false = box27087_3_gram15_left := by decide +kernel

private def box27087_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram15_run32 0 0 3 7 (145819237403848) true).map Grid.toRows)
private def box27087_3_gram15_right : Option (Grid 12) := box27087_3_gram15_rightRows.map Grid.ofRows
private theorem box27087_3_gram15_right_eq : splitChild? row27087Orientation.signs box27087_3_gram15_run32 0 0 3 7 (145819237403848) true = box27087_3_gram15_right := by decide +kernel

private def box27087_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram15_left.bind (run row27087Orientation.signs 6 0x8043605284a0827050a38073))).map Grid.toRows)
private def box27087_3_gram16_run0 : Option (Grid 12) := box27087_3_gram16_run0Rows.map Grid.ofRows
private theorem box27087_3_gram16_run0_eq : (box27087_3_gram15_left.bind (run row27087Orientation.signs 6 0x8043605284a0827050a38073)) = box27087_3_gram16_run0 := by decide +kernel

private theorem box27087_3_gram16_run : box27087_3_gram15_left.bind (run row27087Orientation.signs 6 0x8043605284a0827050a38073) = box27087_3_gram16_run0 :=
  box27087_3_gram16_run0_eq

private def box27087_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram16_run0 0 0 0 7 (135009872172998) false).map Grid.toRows)
private def box27087_3_gram16_left : Option (Grid 12) := box27087_3_gram16_leftRows.map Grid.ofRows
private theorem box27087_3_gram16_left_eq : splitChild? row27087Orientation.signs box27087_3_gram16_run0 0 0 0 7 (135009872172998) false = box27087_3_gram16_left := by decide +kernel

private def box27087_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_3_gram16_run0 0 0 0 7 (135009872172998) true).map Grid.toRows)
private def box27087_3_gram16_right : Option (Grid 12) := box27087_3_gram16_rightRows.map Grid.ofRows
private theorem box27087_3_gram16_right_eq : splitChild? row27087Orientation.signs box27087_3_gram16_run0 0 0 0 7 (135009872172998) true = box27087_3_gram16_right := by decide +kernel

private def box27087_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram16_left.bind (run row27087Orientation.signs 32 0x7642769197819671762174a064a0218042706450714061a842a7917465a38143804363726072605276919781a04150418621532184a074a054a021808270a340a1407140a5308620541061a85087a1748143804376a2a072635284a074a08470a2708270327071308620))).map Grid.toRows)
private def box27087_3_gram17_run0 : Option (Grid 12) := box27087_3_gram17_run0Rows.map Grid.ofRows
private theorem box27087_3_gram17_run0_eq : (box27087_3_gram16_left.bind (run row27087Orientation.signs 32 0x7642769197819671762174a064a0218042706450714061a842a7917465a38143804363726072605276919781a04150418621532184a074a054a021808270a340a1407140a5308620541061a85087a1748143804376a2a072635284a074a08470a2708270327071308620)) = box27087_3_gram17_run0 := by decide +kernel

private def box27087_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram17_run0.bind (run row27087Orientation.signs 21 0x7642769197819671762174a064a0218042706450714061a842a7917465a3814380436372607260527691))).map Grid.toRows)
private def box27087_3_gram17_run32 : Option (Grid 12) := box27087_3_gram17_run32Rows.map Grid.ofRows
private theorem box27087_3_gram17_run32_eq : (box27087_3_gram17_run0.bind (run row27087Orientation.signs 21 0x7642769197819671762174a064a0218042706450714061a842a7917465a3814380436372607260527691)) = box27087_3_gram17_run32 := by decide +kernel

private theorem box27087_3_gram17_run : box27087_3_gram16_left.bind (run row27087Orientation.signs 53 0x7642769197819671762174a064a0218042706450714061a842a7917465a38143804363726072605276919781a04150418621532184a074a054a021808270a340a1407140a5308620541061a85087a1748143804376a2a072635284a074a08470a2708270327071308620) = box27087_3_gram17_run32 :=
  run_from_eq row27087Orientation.signs 32 21 0x7642769197819671762174a064a0218042706450714061a842a7917465a38143804363726072605276919781a04150418621532184a074a054a021808270a340a1407140a5308620541061a85087a1748143804376a2a072635284a074a08470a2708270327071308620 box27087_3_gram17_run0_eq (box27087_3_gram17_run32_eq)

def box27087_3_gram17 : Tree 12 := .close 53 0x7642769197819671762174a064a0218042706450714061a842a7917465a38143804363726072605276919781a04150418621532184a074a054a021808270a340a1407140a5308620541061a85087a1748143804376a2a072635284a074a08470a2708270327071308620
private theorem box27087_3_gram17_checked : box27087_3_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27087_3_gram17_run (by decide +kernel)

private def box27087_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram16_right.bind (run row27087Orientation.signs 3 0x108771a47430))).map Grid.toRows)
private def box27087_3_gram18_run0 : Option (Grid 12) := box27087_3_gram18_run0Rows.map Grid.ofRows
private theorem box27087_3_gram18_run0_eq : (box27087_3_gram16_right.bind (run row27087Orientation.signs 3 0x108771a47430)) = box27087_3_gram18_run0 := by decide +kernel

private theorem box27087_3_gram18_run : box27087_3_gram16_right.bind (run row27087Orientation.signs 3 0x108771a47430) = box27087_3_gram18_run0 :=
  box27087_3_gram18_run0_eq

def box27087_3_gram18 : Tree 12 := .close 3 0x108771a47430
private theorem box27087_3_gram18_checked : box27087_3_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27087_3_gram18_run (by decide +kernel)

def box27087_3_gram16 : Tree 12 := .split 6 0x8043605284a0827050a38073 0 7 (135009872172998) box27087_3_gram17 box27087_3_gram18
private theorem box27087_3_gram16_checked : box27087_3_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27087_3_gram16_run box27087_3_gram16_left_eq box27087_3_gram16_right_eq box27087_3_gram17_checked box27087_3_gram18_checked

private def box27087_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram15_right.bind (run row27087Orientation.signs 32 0x928182719261962196502130321061a792b632756175b2659174907465a3a5735273765381436372537263527691978192819571847182713271734121808270a340743071303210))).map Grid.toRows)
private def box27087_3_gram19_run0 : Option (Grid 12) := box27087_3_gram19_run0Rows.map Grid.ofRows
private theorem box27087_3_gram19_run0_eq : (box27087_3_gram15_right.bind (run row27087Orientation.signs 32 0x928182719261962196502130321061a792b632756175b2659174907465a3a5735273765381436372537263527691978192819571847182713271734121808270a340743071303210)) = box27087_3_gram19_run0 := by decide +kernel

private def box27087_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram19_run0.bind (run row27087Orientation.signs 4 0x9281827192619621))).map Grid.toRows)
private def box27087_3_gram19_run32 : Option (Grid 12) := box27087_3_gram19_run32Rows.map Grid.ofRows
private theorem box27087_3_gram19_run32_eq : (box27087_3_gram19_run0.bind (run row27087Orientation.signs 4 0x9281827192619621)) = box27087_3_gram19_run32 := by decide +kernel

private theorem box27087_3_gram19_run : box27087_3_gram15_right.bind (run row27087Orientation.signs 36 0x928182719261962196502130321061a792b632756175b2659174907465a3a5735273765381436372537263527691978192819571847182713271734121808270a340743071303210) = box27087_3_gram19_run32 :=
  run_from_eq row27087Orientation.signs 32 4 0x928182719261962196502130321061a792b632756175b2659174907465a3a5735273765381436372537263527691978192819571847182713271734121808270a340743071303210 box27087_3_gram19_run0_eq (box27087_3_gram19_run32_eq)

def box27087_3_gram19 : Tree 12 := .close 36 0x928182719261962196502130321061a792b632756175b2659174907465a3a5735273765381436372537263527691978192819571847182713271734121808270a340743071303210
private theorem box27087_3_gram19_checked : box27087_3_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27087_3_gram19_run (by decide +kernel)

def box27087_3_gram15 : Tree 12 := .split 48 0x61a8804384a021808270a14086208043a0726052a04184a08270a17450a3a2538043a57184a074a0a340a14032108043a072a04184a021808270a174a253804384a074a03210a04121808270a530a13092875087a17480a3a072978174307130 3 7 (145819237403848) box27087_3_gram16 box27087_3_gram19
private theorem box27087_3_gram15_checked : box27087_3_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27087_3_gram15_run box27087_3_gram15_left_eq box27087_3_gram15_right_eq box27087_3_gram16_checked box27087_3_gram19_checked

private def box27087_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_3_gram14_right.bind (run row27087Orientation.signs 23 0x4032324142312180827032508240843042a7508780a342838273a072709197818071734174313270713074107310))).map Grid.toRows)
private def box27087_3_gram20_run0 : Option (Grid 12) := box27087_3_gram20_run0Rows.map Grid.ofRows
private theorem box27087_3_gram20_run0_eq : (box27087_3_gram14_right.bind (run row27087Orientation.signs 23 0x4032324142312180827032508240843042a7508780a342838273a072709197818071734174313270713074107310)) = box27087_3_gram20_run0 := by decide +kernel

private theorem box27087_3_gram20_run : box27087_3_gram14_right.bind (run row27087Orientation.signs 23 0x4032324142312180827032508240843042a7508780a342838273a072709197818071734174313270713074107310) = box27087_3_gram20_run0 :=
  box27087_3_gram20_run0_eq

def box27087_3_gram20 : Tree 12 := .close 23 0x4032324142312180827032508240843042a7508780a342838273a072709197818071734174313270713074107310
private theorem box27087_3_gram20_checked : box27087_3_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_3_gram20_run (by decide +kernel)

def box27087_3_gram14 : Tree 12 := .split 7 0x84a080a3a0726072709197407130 0 7 (155092619434496) box27087_3_gram15 box27087_3_gram20
private theorem box27087_3_gram14_checked : box27087_3_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27087_3_gram14_run box27087_3_gram14_left_eq box27087_3_gram14_right_eq box27087_3_gram15_checked box27087_3_gram20_checked

def box27087_3_gram8 : Tree 12 := .split 1 0x7043 0 7 (114927124911500) box27087_3_gram9 box27087_3_gram14
private theorem box27087_3_gram8_checked : box27087_3_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_3_gram8_run box27087_3_gram8_left_eq box27087_3_gram8_right_eq box27087_3_gram9_checked box27087_3_gram14_checked

def box27087_3_gram0 : Tree 12 := .split 12 0xa2534210321070915021215050212150a573a04361529041 3 7 (111046945961443) box27087_3_gram1 box27087_3_gram8
private theorem box27087_3_gram0_checked : box27087_3_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_3_start = true :=
  Tree.checkToFrom_split_eq box27087_3_gram0_run box27087_3_gram0_left_eq box27087_3_gram0_right_eq box27087_3_gram1_checked box27087_3_gram8_checked

def box27087_3 : CoherenceTree 12 := .box box27087_3_gram0

theorem box27087_3_checked : box27087_3.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27087_3_gram0)
    box27087_3_start_eq box27087_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
