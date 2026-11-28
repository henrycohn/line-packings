module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

/-! # Gram checks for row 11156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_11_gram3_run : box11156_11_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram2_left

private def box11156_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram2_left 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11156_11_gram3_left : Option (Grid 12) := box11156_11_gram3_leftRows.map Grid.ofRows
private theorem box11156_11_gram3_left_eq : splitChild? row11156Orientation.signs box11156_11_gram2_left 0 0 3 4 (64819588331418) false = box11156_11_gram3_left := by decide +kernel

private def box11156_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram2_left 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11156_11_gram3_right : Option (Grid 12) := box11156_11_gram3_rightRows.map Grid.ofRows
private theorem box11156_11_gram3_right_eq : splitChild? row11156Orientation.signs box11156_11_gram2_left 0 0 3 4 (64819588331418) true = box11156_11_gram3_right := by decide +kernel

private theorem box11156_11_gram4_run : box11156_11_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram3_left

private def box11156_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram3_left 0 0 3 6 (47375583391745) false).map Grid.toRows)
private def box11156_11_gram4_left : Option (Grid 12) := box11156_11_gram4_leftRows.map Grid.ofRows
private theorem box11156_11_gram4_left_eq : splitChild? row11156Orientation.signs box11156_11_gram3_left 0 0 3 6 (47375583391745) false = box11156_11_gram4_left := by decide +kernel

private def box11156_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram3_left 0 0 3 6 (47375583391745) true).map Grid.toRows)
private def box11156_11_gram4_right : Option (Grid 12) := box11156_11_gram4_rightRows.map Grid.ofRows
private theorem box11156_11_gram4_right_eq : splitChild? row11156Orientation.signs box11156_11_gram3_left 0 0 3 6 (47375583391745) true = box11156_11_gram4_right := by decide +kernel

private def box11156_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram4_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_11_gram5_run0 : Option (Grid 12) := box11156_11_gram5_run0Rows.map Grid.ofRows
private theorem box11156_11_gram5_run0_eq : (box11156_11_gram4_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_11_gram5_run0 := by decide +kernel

private theorem box11156_11_gram5_run : box11156_11_gram4_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_11_gram5_run0 :=
  box11156_11_gram5_run0_eq

private def box11156_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram5_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11156_11_gram5_left : Option (Grid 12) := box11156_11_gram5_leftRows.map Grid.ofRows
private theorem box11156_11_gram5_left_eq : splitChild? row11156Orientation.signs box11156_11_gram5_run0 0 0 3 4 (45157779368258) false = box11156_11_gram5_left := by decide +kernel

private def box11156_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram5_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11156_11_gram5_right : Option (Grid 12) := box11156_11_gram5_rightRows.map Grid.ofRows
private theorem box11156_11_gram5_right_eq : splitChild? row11156Orientation.signs box11156_11_gram5_run0 0 0 3 4 (45157779368258) true = box11156_11_gram5_right := by decide +kernel

private def box11156_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram5_left.bind (run row11156Orientation.signs 32 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a36184903240a13086a9a398a098a6844263a6438643804384903260a340a198a0988694849381934063904390316031a39493649164914381436143604393414031))).map Grid.toRows)
private def box11156_11_gram6_run0 : Option (Grid 12) := box11156_11_gram6_run0Rows.map Grid.ofRows
private theorem box11156_11_gram6_run0_eq : (box11156_11_gram5_left.bind (run row11156Orientation.signs 32 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a36184903240a13086a9a398a098a6844263a6438643804384903260a340a198a0988694849381934063904390316031a39493649164914381436143604393414031)) = box11156_11_gram6_run0 := by decide +kernel

private def box11156_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram6_run0.bind (run row11156Orientation.signs 16 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a361))).map Grid.toRows)
private def box11156_11_gram6_run32 : Option (Grid 12) := box11156_11_gram6_run32Rows.map Grid.ofRows
private theorem box11156_11_gram6_run32_eq : (box11156_11_gram6_run0.bind (run row11156Orientation.signs 16 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a361)) = box11156_11_gram6_run32 := by decide +kernel

private theorem box11156_11_gram6_run : box11156_11_gram5_left.bind (run row11156Orientation.signs 48 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a36184903240a13086a9a398a098a6844263a6438643804384903260a340a198a0988694849381934063904390316031a39493649164914381436143604393414031) = box11156_11_gram6_run32 :=
  run_from_eq row11156Orientation.signs 32 16 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a36184903240a13086a9a398a098a6844263a6438643804384903260a340a198a0988694849381934063904390316031a39493649164914381436143604393414031 box11156_11_gram6_run0_eq (box11156_11_gram6_run32_eq)

def box11156_11_gram6 : Tree 12 := .close 48 0x321032989286218682a593a486a361a3a863a263a1638163a64382432143a36184903240a13086a9a398a098a6844263a6438643804384903260a340a198a0988694849381934063904390316031a39493649164914381436143604393414031
private theorem box11156_11_gram6_checked : box11156_11_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram6_run (by decide +kernel)

private def box11156_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram5_right.bind (run row11156Orientation.signs 11 0x946393a8a398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_11_gram7_run0 : Option (Grid 12) := box11156_11_gram7_run0Rows.map Grid.ofRows
private theorem box11156_11_gram7_run0_eq : (box11156_11_gram5_right.bind (run row11156Orientation.signs 11 0x946393a8a398a341a340a140a0989364904390414031)) = box11156_11_gram7_run0 := by decide +kernel

private theorem box11156_11_gram7_run : box11156_11_gram5_right.bind (run row11156Orientation.signs 11 0x946393a8a398a341a340a140a0989364904390414031) = box11156_11_gram7_run0 :=
  box11156_11_gram7_run0_eq

def box11156_11_gram7 : Tree 12 := .close 11 0x946393a8a398a341a340a140a0989364904390414031
private theorem box11156_11_gram7_checked : box11156_11_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram7_run (by decide +kernel)

def box11156_11_gram5 : Tree 12 := .split 1 0x9364 3 4 (45157779368258) box11156_11_gram6 box11156_11_gram7
private theorem box11156_11_gram5_checked : box11156_11_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram5_run box11156_11_gram5_left_eq box11156_11_gram5_right_eq box11156_11_gram6_checked box11156_11_gram7_checked

private def box11156_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_11_gram8_run0 : Option (Grid 12) := box11156_11_gram8_run0Rows.map Grid.ofRows
private theorem box11156_11_gram8_run0_eq : (box11156_11_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_11_gram8_run0 := by decide +kernel

private theorem box11156_11_gram8_run : box11156_11_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_11_gram8_run0 :=
  box11156_11_gram8_run0_eq

private def box11156_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram8_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11156_11_gram8_left : Option (Grid 12) := box11156_11_gram8_leftRows.map Grid.ofRows
private theorem box11156_11_gram8_left_eq : splitChild? row11156Orientation.signs box11156_11_gram8_run0 0 0 3 4 (45157779368258) false = box11156_11_gram8_left := by decide +kernel

private def box11156_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram8_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11156_11_gram8_right : Option (Grid 12) := box11156_11_gram8_rightRows.map Grid.ofRows
private theorem box11156_11_gram8_right_eq : splitChild? row11156Orientation.signs box11156_11_gram8_run0 0 0 3 4 (45157779368258) true = box11156_11_gram8_right := by decide +kernel

private def box11156_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram8_left.bind (run row11156Orientation.signs 9 0xa098619491439043903193649143a3414031))).map Grid.toRows)
private def box11156_11_gram9_run0 : Option (Grid 12) := box11156_11_gram9_run0Rows.map Grid.ofRows
private theorem box11156_11_gram9_run0_eq : (box11156_11_gram8_left.bind (run row11156Orientation.signs 9 0xa098619491439043903193649143a3414031)) = box11156_11_gram9_run0 := by decide +kernel

private theorem box11156_11_gram9_run : box11156_11_gram8_left.bind (run row11156Orientation.signs 9 0xa098619491439043903193649143a3414031) = box11156_11_gram9_run0 :=
  box11156_11_gram9_run0_eq

private def box11156_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram9_run0 0 0 3 6 (58315389885068) false).map Grid.toRows)
private def box11156_11_gram9_left : Option (Grid 12) := box11156_11_gram9_leftRows.map Grid.ofRows
private theorem box11156_11_gram9_left_eq : splitChild? row11156Orientation.signs box11156_11_gram9_run0 0 0 3 6 (58315389885068) false = box11156_11_gram9_left := by decide +kernel

private def box11156_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram9_run0 0 0 3 6 (58315389885068) true).map Grid.toRows)
private def box11156_11_gram9_right : Option (Grid 12) := box11156_11_gram9_rightRows.map Grid.ofRows
private theorem box11156_11_gram9_right_eq : splitChild? row11156Orientation.signs box11156_11_gram9_run0 0 0 3 6 (58315389885068) true = box11156_11_gram9_right := by decide +kernel

private def box11156_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram9_left.bind (run row11156Orientation.signs 14 0x42a5a263a643a361a163a643a3983260a34093644063614360436031))).map Grid.toRows)
private def box11156_11_gram10_run0 : Option (Grid 12) := box11156_11_gram10_run0Rows.map Grid.ofRows
private theorem box11156_11_gram10_run0_eq : (box11156_11_gram9_left.bind (run row11156Orientation.signs 14 0x42a5a263a643a361a163a643a3983260a34093644063614360436031)) = box11156_11_gram10_run0 := by decide +kernel

private theorem box11156_11_gram10_run : box11156_11_gram9_left.bind (run row11156Orientation.signs 14 0x42a5a263a643a361a163a643a3983260a34093644063614360436031) = box11156_11_gram10_run0 :=
  box11156_11_gram10_run0_eq

def box11156_11_gram10 : Tree 12 := .close 14 0x42a5a263a643a361a163a643a3983260a34093644063614360436031
private theorem box11156_11_gram10_checked : box11156_11_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram10_run (by decide +kernel)

private def box11156_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram9_right.bind (run row11156Orientation.signs 32 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243b34254ba86a987a6b4a6b4a5b2a542a5b6a4b3a4a254a7638463a263a643a36154ba86a9b4a6b6a4a163a6433260a398a340a0848493b4a59364546360436031))).map Grid.toRows)
private def box11156_11_gram11_run0 : Option (Grid 12) := box11156_11_gram11_run0Rows.map Grid.ofRows
private theorem box11156_11_gram11_run0_eq : (box11156_11_gram9_right.bind (run row11156Orientation.signs 32 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243b34254ba86a987a6b4a6b4a5b2a542a5b6a4b3a4a254a7638463a263a643a36154ba86a9b4a6b6a4a163a6433260a398a340a0848493b4a59364546360436031)) = box11156_11_gram11_run0 := by decide +kernel

private def box11156_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram11_run0.bind (run row11156Orientation.signs 15 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243))).map Grid.toRows)
private def box11156_11_gram11_run32 : Option (Grid 12) := box11156_11_gram11_run32Rows.map Grid.ofRows
private theorem box11156_11_gram11_run32_eq : (box11156_11_gram11_run0.bind (run row11156Orientation.signs 15 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243)) = box11156_11_gram11_run32 := by decide +kernel

private theorem box11156_11_gram11_run : box11156_11_gram9_right.bind (run row11156Orientation.signs 47 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243b34254ba86a987a6b4a6b4a5b2a542a5b6a4b3a4a254a7638463a263a643a36154ba86a9b4a6b6a4a163a6433260a398a340a0848493b4a59364546360436031) = box11156_11_gram11_run32 :=
  run_from_eq row11156Orientation.signs 32 15 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243b34254ba86a987a6b4a6b4a5b2a542a5b6a4b3a4a254a7638463a263a643a36154ba86a9b4a6b6a4a163a6433260a398a340a0848493b4a59364546360436031 box11156_11_gram11_run0_eq (box11156_11_gram11_run32_eq)

def box11156_11_gram11 : Tree 12 := .close 47 0x5142213054bab4a542a551a432848254b483b87387638463a163a2438243b34254ba86a987a6b4a6b4a5b2a542a5b6a4b3a4a254a7638463a263a643a36154ba86a9b4a6b6a4a163a6433260a398a340a0848493b4a59364546360436031
private theorem box11156_11_gram11_checked : box11156_11_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram11_run (by decide +kernel)

def box11156_11_gram9 : Tree 12 := .split 9 0xa098619491439043903193649143a3414031 3 6 (58315389885068) box11156_11_gram10 box11156_11_gram11
private theorem box11156_11_gram9_checked : box11156_11_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram9_run box11156_11_gram9_left_eq box11156_11_gram9_right_eq box11156_11_gram10_checked box11156_11_gram11_checked

private def box11156_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram8_right.bind (run row11156Orientation.signs 32 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643a043b632a3418490a14054baa398b4a5a0848043b34253428490a340324054baa098426390438043b43284903240b4a593648493546365439043a04190414031))).map Grid.toRows)
private def box11156_11_gram12_run0 : Option (Grid 12) := box11156_11_gram12_run0Rows.map Grid.ofRows
private theorem box11156_11_gram12_run0_eq : (box11156_11_gram8_right.bind (run row11156Orientation.signs 32 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643a043b632a3418490a14054baa398b4a5a0848043b34253428490a340324054baa098426390438043b43284903240b4a593648493546365439043a04190414031)) = box11156_11_gram12_run0 := by decide +kernel

private def box11156_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram12_run0.bind (run row11156Orientation.signs 21 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643))).map Grid.toRows)
private def box11156_11_gram12_run32 : Option (Grid 12) := box11156_11_gram12_run32Rows.map Grid.ofRows
private theorem box11156_11_gram12_run32_eq : (box11156_11_gram12_run0.bind (run row11156Orientation.signs 21 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643)) = box11156_11_gram12_run32 := by decide +kernel

private theorem box11156_11_gram12_run : box11156_11_gram8_right.bind (run row11156Orientation.signs 53 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643a043b632a3418490a14054baa398b4a5a0848043b34253428490a340324054baa098426390438043b43284903240b4a593648493546365439043a04190414031) = box11156_11_gram12_run32 :=
  run_from_eq row11156Orientation.signs 32 21 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643a043b632a3418490a14054baa398b4a5a0848043b34253428490a340324054baa098426390438043b43284903240b4a593648493546365439043a04190414031 box11156_11_gram12_run0_eq (box11156_11_gram12_run32_eq)

def box11156_11_gram12 : Tree 12 := .close 53 0xa154a143514353423240542054bab4a65386b4a542a5b6a451a450a48694538486a384a3a263a163a643a043b632a3418490a14054baa398b4a5a0848043b34253428490a340324054baa098426390438043b43284903240b4a593648493546365439043a04190414031
private theorem box11156_11_gram12_checked : box11156_11_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram12_run (by decide +kernel)

def box11156_11_gram8 : Tree 12 := .split 1 0x9364 3 4 (45157779368258) box11156_11_gram9 box11156_11_gram12
private theorem box11156_11_gram8_checked : box11156_11_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram8_run box11156_11_gram8_left_eq box11156_11_gram8_right_eq box11156_11_gram9_checked box11156_11_gram12_checked

def box11156_11_gram4 : Tree 12 := .split 0 0x0 3 6 (47375583391745) box11156_11_gram5 box11156_11_gram8
private theorem box11156_11_gram4_checked : box11156_11_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram4_run box11156_11_gram4_left_eq box11156_11_gram4_right_eq box11156_11_gram5_checked box11156_11_gram8_checked

private def box11156_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram3_right.bind (run row11156Orientation.signs 2 0xa1424031))).map Grid.toRows)
private def box11156_11_gram13_run0 : Option (Grid 12) := box11156_11_gram13_run0Rows.map Grid.ofRows
private theorem box11156_11_gram13_run0_eq : (box11156_11_gram3_right.bind (run row11156Orientation.signs 2 0xa1424031)) = box11156_11_gram13_run0 := by decide +kernel

private theorem box11156_11_gram13_run : box11156_11_gram3_right.bind (run row11156Orientation.signs 2 0xa1424031) = box11156_11_gram13_run0 :=
  box11156_11_gram13_run0_eq

private def box11156_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram13_run0 0 0 3 6 (47375583391745) false).map Grid.toRows)
private def box11156_11_gram13_left : Option (Grid 12) := box11156_11_gram13_leftRows.map Grid.ofRows
private theorem box11156_11_gram13_left_eq : splitChild? row11156Orientation.signs box11156_11_gram13_run0 0 0 3 6 (47375583391745) false = box11156_11_gram13_left := by decide +kernel

private def box11156_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram13_run0 0 0 3 6 (47375583391745) true).map Grid.toRows)
private def box11156_11_gram13_right : Option (Grid 12) := box11156_11_gram13_rightRows.map Grid.ofRows
private theorem box11156_11_gram13_right_eq : splitChild? row11156Orientation.signs box11156_11_gram13_run0 0 0 3 6 (47375583391745) true = box11156_11_gram13_right := by decide +kernel

private def box11156_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram13_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_11_gram14_run0 : Option (Grid 12) := box11156_11_gram14_run0Rows.map Grid.ofRows
private theorem box11156_11_gram14_run0_eq : (box11156_11_gram13_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_11_gram14_run0 := by decide +kernel

private theorem box11156_11_gram14_run : box11156_11_gram13_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_11_gram14_run0 :=
  box11156_11_gram14_run0_eq

private def box11156_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram14_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11156_11_gram14_left : Option (Grid 12) := box11156_11_gram14_leftRows.map Grid.ofRows
private theorem box11156_11_gram14_left_eq : splitChild? row11156Orientation.signs box11156_11_gram14_run0 0 0 3 4 (84481397294578) false = box11156_11_gram14_left := by decide +kernel

private def box11156_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram14_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11156_11_gram14_right : Option (Grid 12) := box11156_11_gram14_rightRows.map Grid.ofRows
private theorem box11156_11_gram14_right_eq : splitChild? row11156Orientation.signs box11156_11_gram14_run0 0 0 3 4 (84481397294578) true = box11156_11_gram14_right := by decide +kernel

private def box11156_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram14_left.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989043936490414031))).map Grid.toRows)
private def box11156_11_gram15_run0 : Option (Grid 12) := box11156_11_gram15_run0Rows.map Grid.ofRows
private theorem box11156_11_gram15_run0_eq : (box11156_11_gram14_left.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989043936490414031)) = box11156_11_gram15_run0 := by decide +kernel

private theorem box11156_11_gram15_run : box11156_11_gram14_left.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989043936490414031) = box11156_11_gram15_run0 :=
  box11156_11_gram15_run0_eq

def box11156_11_gram15 : Tree 12 := .close 9 0xa398a341a340a140a0989043936490414031
private theorem box11156_11_gram15_checked : box11156_11_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram15_run (by decide +kernel)

private def box11156_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram14_right.bind (run row11156Orientation.signs 16 0xa431a143a132a3413240a1402130a398a098936421439043a342904140313240))).map Grid.toRows)
private def box11156_11_gram16_run0 : Option (Grid 12) := box11156_11_gram16_run0Rows.map Grid.ofRows
private theorem box11156_11_gram16_run0_eq : (box11156_11_gram14_right.bind (run row11156Orientation.signs 16 0xa431a143a132a3413240a1402130a398a098936421439043a342904140313240)) = box11156_11_gram16_run0 := by decide +kernel

private theorem box11156_11_gram16_run : box11156_11_gram14_right.bind (run row11156Orientation.signs 16 0xa431a143a132a3413240a1402130a398a098936421439043a342904140313240) = box11156_11_gram16_run0 :=
  box11156_11_gram16_run0_eq

def box11156_11_gram16 : Tree 12 := .close 16 0xa431a143a132a3413240a1402130a398a098936421439043a342904140313240
private theorem box11156_11_gram16_checked : box11156_11_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram16_run (by decide +kernel)

def box11156_11_gram14 : Tree 12 := .split 1 0x9364 3 4 (84481397294578) box11156_11_gram15 box11156_11_gram16
private theorem box11156_11_gram14_checked : box11156_11_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram14_run box11156_11_gram14_left_eq box11156_11_gram14_right_eq box11156_11_gram15_checked box11156_11_gram16_checked

private theorem box11156_11_gram17_run : box11156_11_gram13_right.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram13_right :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram13_right

private def box11156_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram13_right 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11156_11_gram17_left : Option (Grid 12) := box11156_11_gram17_leftRows.map Grid.ofRows
private theorem box11156_11_gram17_left_eq : splitChild? row11156Orientation.signs box11156_11_gram13_right 0 0 3 4 (84481397294578) false = box11156_11_gram17_left := by decide +kernel

private def box11156_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram13_right 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11156_11_gram17_right : Option (Grid 12) := box11156_11_gram17_rightRows.map Grid.ofRows
private theorem box11156_11_gram17_right_eq : splitChild? row11156Orientation.signs box11156_11_gram13_right 0 0 3 4 (84481397294578) true = box11156_11_gram17_right := by decide +kernel

private def box11156_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram17_left.bind (run row11156Orientation.signs 32 0xa194a184918484a3a983a94391438143a34193a88496869486a384a3a643a132a3418490a1402130a398a098804390628490a340a09892644263a243924390436032324093646043a341a04190414031))).map Grid.toRows)
private def box11156_11_gram18_run0 : Option (Grid 12) := box11156_11_gram18_run0Rows.map Grid.ofRows
private theorem box11156_11_gram18_run0_eq : (box11156_11_gram17_left.bind (run row11156Orientation.signs 32 0xa194a184918484a3a983a94391438143a34193a88496869486a384a3a643a132a3418490a1402130a398a098804390628490a340a09892644263a243924390436032324093646043a341a04190414031)) = box11156_11_gram18_run0 := by decide +kernel

private def box11156_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram18_run0.bind (run row11156Orientation.signs 8 0xa194a184918484a3a983a94391438143))).map Grid.toRows)
private def box11156_11_gram18_run32 : Option (Grid 12) := box11156_11_gram18_run32Rows.map Grid.ofRows
private theorem box11156_11_gram18_run32_eq : (box11156_11_gram18_run0.bind (run row11156Orientation.signs 8 0xa194a184918484a3a983a94391438143)) = box11156_11_gram18_run32 := by decide +kernel

private theorem box11156_11_gram18_run : box11156_11_gram17_left.bind (run row11156Orientation.signs 40 0xa194a184918484a3a983a94391438143a34193a88496869486a384a3a643a132a3418490a1402130a398a098804390628490a340a09892644263a243924390436032324093646043a341a04190414031) = box11156_11_gram18_run32 :=
  run_from_eq row11156Orientation.signs 32 8 0xa194a184918484a3a983a94391438143a34193a88496869486a384a3a643a132a3418490a1402130a398a098804390628490a340a09892644263a243924390436032324093646043a341a04190414031 box11156_11_gram18_run0_eq (box11156_11_gram18_run32_eq)

def box11156_11_gram18 : Tree 12 := .close 40 0xa194a184918484a3a983a94391438143a34193a88496869486a384a3a643a132a3418490a1402130a398a098804390628490a340a09892644263a243924390436032324093646043a341a04190414031
private theorem box11156_11_gram18_checked : box11156_11_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram18_run (by decide +kernel)

private def box11156_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram17_right.bind (run row11156Orientation.signs 32 0xa386a6948694a68484a3a98393628490a3988694926484a342638043936290626042a3418490324092644263a163a6439062a63260323240a39893649264426392439362a342a34140313240))).map Grid.toRows)
private def box11156_11_gram19_run0 : Option (Grid 12) := box11156_11_gram19_run0Rows.map Grid.ofRows
private theorem box11156_11_gram19_run0_eq : (box11156_11_gram17_right.bind (run row11156Orientation.signs 32 0xa386a6948694a68484a3a98393628490a3988694926484a342638043936290626042a3418490324092644263a163a6439062a63260323240a39893649264426392439362a342a34140313240)) = box11156_11_gram19_run0 := by decide +kernel

private def box11156_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram19_run0.bind (run row11156Orientation.signs 6 0xa386a6948694a68484a3a983))).map Grid.toRows)
private def box11156_11_gram19_run32 : Option (Grid 12) := box11156_11_gram19_run32Rows.map Grid.ofRows
private theorem box11156_11_gram19_run32_eq : (box11156_11_gram19_run0.bind (run row11156Orientation.signs 6 0xa386a6948694a68484a3a983)) = box11156_11_gram19_run32 := by decide +kernel

private theorem box11156_11_gram19_run : box11156_11_gram17_right.bind (run row11156Orientation.signs 38 0xa386a6948694a68484a3a98393628490a3988694926484a342638043936290626042a3418490324092644263a163a6439062a63260323240a39893649264426392439362a342a34140313240) = box11156_11_gram19_run32 :=
  run_from_eq row11156Orientation.signs 32 6 0xa386a6948694a68484a3a98393628490a3988694926484a342638043936290626042a3418490324092644263a163a6439062a63260323240a39893649264426392439362a342a34140313240 box11156_11_gram19_run0_eq (box11156_11_gram19_run32_eq)

def box11156_11_gram19 : Tree 12 := .close 38 0xa386a6948694a68484a3a98393628490a3988694926484a342638043936290626042a3418490324092644263a163a6439062a63260323240a39893649264426392439362a342a34140313240
private theorem box11156_11_gram19_checked : box11156_11_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram19_run (by decide +kernel)

def box11156_11_gram17 : Tree 12 := .split 0 0x0 3 4 (84481397294578) box11156_11_gram18 box11156_11_gram19
private theorem box11156_11_gram17_checked : box11156_11_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram17_run box11156_11_gram17_left_eq box11156_11_gram17_right_eq box11156_11_gram18_checked box11156_11_gram19_checked

def box11156_11_gram13 : Tree 12 := .split 2 0xa1424031 3 6 (47375583391745) box11156_11_gram14 box11156_11_gram17
private theorem box11156_11_gram13_checked : box11156_11_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram13_run box11156_11_gram13_left_eq box11156_11_gram13_right_eq box11156_11_gram14_checked box11156_11_gram17_checked

def box11156_11_gram3 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11156_11_gram4 box11156_11_gram13
theorem box11156_11_gram3_checked : box11156_11_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram3_run box11156_11_gram3_left_eq box11156_11_gram3_right_eq box11156_11_gram4_checked box11156_11_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
