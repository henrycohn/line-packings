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
private theorem box11104_11_gram3_run : box11104_11_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_11_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_11_gram2_left

private def box11104_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram2_left 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11104_11_gram3_left : Option (Grid 12) := box11104_11_gram3_leftRows.map Grid.ofRows
private theorem box11104_11_gram3_left_eq : splitChild? row11104Orientation.signs box11104_11_gram2_left 0 0 3 4 (64819588331418) false = box11104_11_gram3_left := by decide +kernel

private def box11104_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram2_left 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11104_11_gram3_right : Option (Grid 12) := box11104_11_gram3_rightRows.map Grid.ofRows
private theorem box11104_11_gram3_right_eq : splitChild? row11104Orientation.signs box11104_11_gram2_left 0 0 3 4 (64819588331418) true = box11104_11_gram3_right := by decide +kernel

private theorem box11104_11_gram4_run : box11104_11_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_11_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_11_gram3_left

private def box11104_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram3_left 0 0 3 6 (47122765916737) false).map Grid.toRows)
private def box11104_11_gram4_left : Option (Grid 12) := box11104_11_gram4_leftRows.map Grid.ofRows
private theorem box11104_11_gram4_left_eq : splitChild? row11104Orientation.signs box11104_11_gram3_left 0 0 3 6 (47122765916737) false = box11104_11_gram4_left := by decide +kernel

private def box11104_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram3_left 0 0 3 6 (47122765916737) true).map Grid.toRows)
private def box11104_11_gram4_right : Option (Grid 12) := box11104_11_gram4_rightRows.map Grid.ofRows
private theorem box11104_11_gram4_right_eq : splitChild? row11104Orientation.signs box11104_11_gram3_left 0 0 3 6 (47122765916737) true = box11104_11_gram4_right := by decide +kernel

private def box11104_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram4_left.bind (run row11104Orientation.signs 4 0x3260603232606031))).map Grid.toRows)
private def box11104_11_gram5_run0 : Option (Grid 12) := box11104_11_gram5_run0Rows.map Grid.ofRows
private theorem box11104_11_gram5_run0_eq : (box11104_11_gram4_left.bind (run row11104Orientation.signs 4 0x3260603232606031)) = box11104_11_gram5_run0 := by decide +kernel

private theorem box11104_11_gram5_run : box11104_11_gram4_left.bind (run row11104Orientation.signs 4 0x3260603232606031) = box11104_11_gram5_run0 :=
  box11104_11_gram5_run0_eq

private def box11104_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram5_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11104_11_gram5_left : Option (Grid 12) := box11104_11_gram5_leftRows.map Grid.ofRows
private theorem box11104_11_gram5_left_eq : splitChild? row11104Orientation.signs box11104_11_gram5_run0 0 0 3 4 (45157779368258) false = box11104_11_gram5_left := by decide +kernel

private def box11104_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram5_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11104_11_gram5_right : Option (Grid 12) := box11104_11_gram5_rightRows.map Grid.ofRows
private theorem box11104_11_gram5_right_eq : splitChild? row11104Orientation.signs box11104_11_gram5_run0 0 0 3 4 (45157779368258) true = box11104_11_gram5_right := by decide +kernel

private def box11104_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram5_left.bind (run row11104Orientation.signs 16 0x8043849040639043934190316031a3b7b397a394936491649143614393414031))).map Grid.toRows)
private def box11104_11_gram6_run0 : Option (Grid 12) := box11104_11_gram6_run0Rows.map Grid.ofRows
private theorem box11104_11_gram6_run0_eq : (box11104_11_gram5_left.bind (run row11104Orientation.signs 16 0x8043849040639043934190316031a3b7b397a394936491649143614393414031)) = box11104_11_gram6_run0 := by decide +kernel

private theorem box11104_11_gram6_run : box11104_11_gram5_left.bind (run row11104Orientation.signs 16 0x8043849040639043934190316031a3b7b397a394936491649143614393414031) = box11104_11_gram6_run0 :=
  box11104_11_gram6_run0_eq

private def box11104_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram6_run0 0 0 3 6 (36309368160917) false).map Grid.toRows)
private def box11104_11_gram6_left : Option (Grid 12) := box11104_11_gram6_leftRows.map Grid.ofRows
private theorem box11104_11_gram6_left_eq : splitChild? row11104Orientation.signs box11104_11_gram6_run0 0 0 3 6 (36309368160917) false = box11104_11_gram6_left := by decide +kernel

private def box11104_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram6_run0 0 0 3 6 (36309368160917) true).map Grid.toRows)
private def box11104_11_gram6_right : Option (Grid 12) := box11104_11_gram6_rightRows.map Grid.ofRows
private theorem box11104_11_gram6_right_eq : splitChild? row11104Orientation.signs box11104_11_gram6_run0 0 0 3 6 (36309368160917) true = box11104_11_gram6_right := by decide +kernel

private def box11104_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram6_left.bind (run row11104Orientation.signs 32 0x40b5b4a5b5a4b584b483b073546340635043504265324361603140318490324054bab397b5849364b483546342634063614390438043653243619031603184903240b3979364916442637063406361438043603184903260))).map Grid.toRows)
private def box11104_11_gram7_run0 : Option (Grid 12) := box11104_11_gram7_run0Rows.map Grid.ofRows
private theorem box11104_11_gram7_run0_eq : (box11104_11_gram6_left.bind (run row11104Orientation.signs 32 0x40b5b4a5b5a4b584b483b073546340635043504265324361603140318490324054bab397b5849364b483546342634063614390438043653243619031603184903240b3979364916442637063406361438043603184903260)) = box11104_11_gram7_run0 := by decide +kernel

private def box11104_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram7_run0.bind (run row11104Orientation.signs 12 0x40b5b4a5b5a4b584b483b073546340635043504265324361))).map Grid.toRows)
private def box11104_11_gram7_run32 : Option (Grid 12) := box11104_11_gram7_run32Rows.map Grid.ofRows
private theorem box11104_11_gram7_run32_eq : (box11104_11_gram7_run0.bind (run row11104Orientation.signs 12 0x40b5b4a5b5a4b584b483b073546340635043504265324361)) = box11104_11_gram7_run32 := by decide +kernel

private theorem box11104_11_gram7_run : box11104_11_gram6_left.bind (run row11104Orientation.signs 44 0x40b5b4a5b5a4b584b483b073546340635043504265324361603140318490324054bab397b5849364b483546342634063614390438043653243619031603184903240b3979364916442637063406361438043603184903260) = box11104_11_gram7_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x40b5b4a5b5a4b584b483b073546340635043504265324361603140318490324054bab397b5849364b483546342634063614390438043653243619031603184903240b3979364916442637063406361438043603184903260 box11104_11_gram7_run0_eq (box11104_11_gram7_run32_eq)

def box11104_11_gram7 : Tree 12 := .close 44 0x40b5b4a5b5a4b584b483b073546340635043504265324361603140318490324054bab397b5849364b483546342634063614390438043653243619031603184903240b3979364916442637063406361438043603184903260
private theorem box11104_11_gram7_checked : box11104_11_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram7_run (by decide +kernel)

private def box11104_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram6_right.bind (run row11104Orientation.signs 32 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240a254546342636532324054bab584b483546342636532849032404263804384903240426340639043804390316031849032409364916440636143804360318490))).map Grid.toRows)
private def box11104_11_gram8_run0 : Option (Grid 12) := box11104_11_gram8_run0Rows.map Grid.ofRows
private theorem box11104_11_gram8_run0_eq : (box11104_11_gram6_right.bind (run row11104Orientation.signs 32 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240a254546342636532324054bab584b483546342636532849032404263804384903240426340639043804390316031849032409364916440636143804360318490)) = box11104_11_gram8_run0 := by decide +kernel

private def box11104_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram8_run0.bind (run row11104Orientation.signs 32 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240))).map Grid.toRows)
private def box11104_11_gram8_run32 : Option (Grid 12) := box11104_11_gram8_run32Rows.map Grid.ofRows
private theorem box11104_11_gram8_run32_eq : (box11104_11_gram8_run0.bind (run row11104Orientation.signs 32 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240)) = box11104_11_gram8_run32 := by decide +kernel

private def box11104_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram8_run32.bind (run row11104Orientation.signs 5 0xa376a36553a4a364a654))).map Grid.toRows)
private def box11104_11_gram8_run64 : Option (Grid 12) := box11104_11_gram8_run64Rows.map Grid.ofRows
private theorem box11104_11_gram8_run64_eq : (box11104_11_gram8_run32.bind (run row11104Orientation.signs 5 0xa376a36553a4a364a654)) = box11104_11_gram8_run64 := by decide +kernel

private theorem box11104_11_gram8_run : box11104_11_gram6_right.bind (run row11104Orientation.signs 69 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240a254546342636532324054bab584b483546342636532849032404263804384903240426340639043804390316031849032409364916440636143804360318490) = box11104_11_gram8_run64 :=
  run_from_eq row11104Orientation.signs 32 37 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240a254546342636532324054bab584b483546342636532849032404263804384903240426340639043804390316031849032409364916440636143804360318490 box11104_11_gram8_run0_eq (run_from_eq row11104Orientation.signs 32 5 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240 box11104_11_gram8_run32_eq (box11104_11_gram8_run64_eq))

def box11104_11_gram8 : Tree 12 := .close 69 0xa376a36553a4a364a65465a354a3a653a643a7b9a376a964a3645463a653a643a34265323240a7b9a376a964a653a253a643a342a3764263a653a253a3426532a253a643a642a3423240a254546342636532324054bab584b483546342636532849032404263804384903240426340639043804390316031849032409364916440636143804360318490
private theorem box11104_11_gram8_checked : box11104_11_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram8_run (by decide +kernel)

def box11104_11_gram6 : Tree 12 := .split 16 0x8043849040639043934190316031a3b7b397a394936491649143614393414031 3 6 (36309368160917) box11104_11_gram7 box11104_11_gram8
private theorem box11104_11_gram6_checked : box11104_11_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram6_run box11104_11_gram6_left_eq box11104_11_gram6_right_eq box11104_11_gram7_checked box11104_11_gram8_checked

private def box11104_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram5_right.bind (run row11104Orientation.signs 32 0x65a3a643a342a3b7a764a653a253a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043a632653232407430a3b7b3979364426370636043a34190414031))).map Grid.toRows)
private def box11104_11_gram9_run0 : Option (Grid 12) := box11104_11_gram9_run0Rows.map Grid.ofRows
private theorem box11104_11_gram9_run0_eq : (box11104_11_gram5_right.bind (run row11104Orientation.signs 32 0x65a3a643a342a3b7a764a653a253a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043a632653232407430a3b7b3979364426370636043a34190414031)) = box11104_11_gram9_run0 := by decide +kernel

private def box11104_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram9_run0.bind (run row11104Orientation.signs 5 0x65a3a643a342a3b7a764))).map Grid.toRows)
private def box11104_11_gram9_run32 : Option (Grid 12) := box11104_11_gram9_run32Rows.map Grid.ofRows
private theorem box11104_11_gram9_run32_eq : (box11104_11_gram9_run0.bind (run row11104Orientation.signs 5 0x65a3a643a342a3b7a764)) = box11104_11_gram9_run32 := by decide +kernel

private theorem box11104_11_gram9_run : box11104_11_gram5_right.bind (run row11104Orientation.signs 37 0x65a3a643a342a3b7a764a653a253a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043a632653232407430a3b7b3979364426370636043a34190414031) = box11104_11_gram9_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x65a3a643a342a3b7a764a653a253a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043a632653232407430a3b7b3979364426370636043a34190414031 box11104_11_gram9_run0_eq (box11104_11_gram9_run32_eq)

def box11104_11_gram9 : Tree 12 := .close 37 0x65a3a643a342a3b7a764a653a253a342a3b7a764a653a2536532a3403240a0b9a097a364a254b07354634263a6539043a632653232407430a3b7b3979364426370636043a34190414031
private theorem box11104_11_gram9_checked : box11104_11_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram9_run (by decide +kernel)

def box11104_11_gram5 : Tree 12 := .split 4 0x3260603232606031 3 4 (45157779368258) box11104_11_gram6 box11104_11_gram9
private theorem box11104_11_gram5_checked : box11104_11_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram5_run box11104_11_gram5_left_eq box11104_11_gram5_right_eq box11104_11_gram6_checked box11104_11_gram9_checked

private theorem box11104_11_gram10_run : box11104_11_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_11_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_11_gram4_right

private def box11104_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram4_right 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11104_11_gram10_left : Option (Grid 12) := box11104_11_gram10_leftRows.map Grid.ofRows
private theorem box11104_11_gram10_left_eq : splitChild? row11104Orientation.signs box11104_11_gram4_right 0 0 3 4 (45157779368258) false = box11104_11_gram10_left := by decide +kernel

private def box11104_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram4_right 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11104_11_gram10_right : Option (Grid 12) := box11104_11_gram10_rightRows.map Grid.ofRows
private theorem box11104_11_gram10_right_eq : splitChild? row11104Orientation.signs box11104_11_gram4_right 0 0 3 4 (45157779368258) true = box11104_11_gram10_right := by decide +kernel

private def box11104_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram10_left.bind (run row11104Orientation.signs 3 0x603165434031))).map Grid.toRows)
private def box11104_11_gram11_run0 : Option (Grid 12) := box11104_11_gram11_run0Rows.map Grid.ofRows
private theorem box11104_11_gram11_run0_eq : (box11104_11_gram10_left.bind (run row11104Orientation.signs 3 0x603165434031)) = box11104_11_gram11_run0 := by decide +kernel

private theorem box11104_11_gram11_run : box11104_11_gram10_left.bind (run row11104Orientation.signs 3 0x603165434031) = box11104_11_gram11_run0 :=
  box11104_11_gram11_run0_eq

private def box11104_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram11_run0 0 0 3 6 (57936163672557) false).map Grid.toRows)
private def box11104_11_gram11_left : Option (Grid 12) := box11104_11_gram11_leftRows.map Grid.ofRows
private theorem box11104_11_gram11_left_eq : splitChild? row11104Orientation.signs box11104_11_gram11_run0 0 0 3 6 (57936163672557) false = box11104_11_gram11_left := by decide +kernel

private def box11104_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram11_run0 0 0 3 6 (57936163672557) true).map Grid.toRows)
private def box11104_11_gram11_right : Option (Grid 12) := box11104_11_gram11_rightRows.map Grid.ofRows
private theorem box11104_11_gram11_right_eq : splitChild? row11104Orientation.signs box11104_11_gram11_run0 0 0 3 6 (57936163672557) true = box11104_11_gram11_right := by decide +kernel

private def box11104_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram11_left.bind (run row11104Orientation.signs 7 0x4263326070634063603161436043))).map Grid.toRows)
private def box11104_11_gram12_run0 : Option (Grid 12) := box11104_11_gram12_run0Rows.map Grid.ofRows
private theorem box11104_11_gram12_run0_eq : (box11104_11_gram11_left.bind (run row11104Orientation.signs 7 0x4263326070634063603161436043)) = box11104_11_gram12_run0 := by decide +kernel

private theorem box11104_11_gram12_run : box11104_11_gram11_left.bind (run row11104Orientation.signs 7 0x4263326070634063603161436043) = box11104_11_gram12_run0 :=
  box11104_11_gram12_run0_eq

private def box11104_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram12_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11104_11_gram12_left : Option (Grid 12) := box11104_11_gram12_leftRows.map Grid.ofRows
private theorem box11104_11_gram12_left_eq : splitChild? row11104Orientation.signs box11104_11_gram12_run0 0 0 3 4 (35326874886678) false = box11104_11_gram12_left := by decide +kernel

private def box11104_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram12_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11104_11_gram12_right : Option (Grid 12) := box11104_11_gram12_rightRows.map Grid.ofRows
private theorem box11104_11_gram12_right_eq : splitChild? row11104Orientation.signs box11104_11_gram12_run0 0 0 3 4 (35326874886678) true = box11104_11_gram12_right := by decide +kernel

private def box11104_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram12_left.bind (run row11104Orientation.signs 27 0x61a5a17575a451a4a674a154756354636532752132602140a7b9a1979764548375637463726371635163614360436532634140317430))).map Grid.toRows)
private def box11104_11_gram13_run0 : Option (Grid 12) := box11104_11_gram13_run0Rows.map Grid.ofRows
private theorem box11104_11_gram13_run0_eq : (box11104_11_gram12_left.bind (run row11104Orientation.signs 27 0x61a5a17575a451a4a674a154756354636532752132602140a7b9a1979764548375637463726371635163614360436532634140317430)) = box11104_11_gram13_run0 := by decide +kernel

private theorem box11104_11_gram13_run : box11104_11_gram12_left.bind (run row11104Orientation.signs 27 0x61a5a17575a451a4a674a154756354636532752132602140a7b9a1979764548375637463726371635163614360436532634140317430) = box11104_11_gram13_run0 :=
  box11104_11_gram13_run0_eq

def box11104_11_gram13 : Tree 12 := .close 27 0x61a5a17575a451a4a674a154756354636532752132602140a7b9a1979764548375637463726371635163614360436532634140317430
private theorem box11104_11_gram13_checked : box11104_11_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram13_run (by decide +kernel)

private def box11104_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram12_right.bind (run row11104Orientation.signs 32 0x21a52175a16575a451a4a674a274a764a164a15454637263426351632163a653754365325432a3413240a7b9a197a674a37497647463426371636143403132407430))).map Grid.toRows)
private def box11104_11_gram14_run0 : Option (Grid 12) := box11104_11_gram14_run0Rows.map Grid.ofRows
private theorem box11104_11_gram14_run0_eq : (box11104_11_gram12_right.bind (run row11104Orientation.signs 32 0x21a52175a16575a451a4a674a274a764a164a15454637263426351632163a653754365325432a3413240a7b9a197a674a37497647463426371636143403132407430)) = box11104_11_gram14_run0 := by decide +kernel

private def box11104_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram14_run0.bind (run row11104Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box11104_11_gram14_run32 : Option (Grid 12) := box11104_11_gram14_run32Rows.map Grid.ofRows
private theorem box11104_11_gram14_run32_eq : (box11104_11_gram14_run0.bind (run row11104Orientation.signs 1 0x21a5)) = box11104_11_gram14_run32 := by decide +kernel

private theorem box11104_11_gram14_run : box11104_11_gram12_right.bind (run row11104Orientation.signs 33 0x21a52175a16575a451a4a674a274a764a164a15454637263426351632163a653754365325432a3413240a7b9a197a674a37497647463426371636143403132407430) = box11104_11_gram14_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0x21a52175a16575a451a4a674a274a764a164a15454637263426351632163a653754365325432a3413240a7b9a197a674a37497647463426371636143403132407430 box11104_11_gram14_run0_eq (box11104_11_gram14_run32_eq)

def box11104_11_gram14 : Tree 12 := .close 33 0x21a52175a16575a451a4a674a274a764a164a15454637263426351632163a653754365325432a3413240a7b9a197a674a37497647463426371636143403132407430
private theorem box11104_11_gram14_checked : box11104_11_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram14_run (by decide +kernel)

def box11104_11_gram12 : Tree 12 := .split 7 0x4263326070634063603161436043 3 4 (35326874886678) box11104_11_gram13 box11104_11_gram14
private theorem box11104_11_gram12_checked : box11104_11_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram12_run box11104_11_gram12_left_eq box11104_11_gram12_right_eq box11104_11_gram13_checked box11104_11_gram14_checked

private def box11104_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram11_right.bind (run row11104Orientation.signs 8 0x70637562653260313260726360433260))).map Grid.toRows)
private def box11104_11_gram15_run0 : Option (Grid 12) := box11104_11_gram15_run0Rows.map Grid.ofRows
private theorem box11104_11_gram15_run0_eq : (box11104_11_gram11_right.bind (run row11104Orientation.signs 8 0x70637562653260313260726360433260)) = box11104_11_gram15_run0 := by decide +kernel

private theorem box11104_11_gram15_run : box11104_11_gram11_right.bind (run row11104Orientation.signs 8 0x70637562653260313260726360433260) = box11104_11_gram15_run0 :=
  box11104_11_gram15_run0_eq

private def box11104_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram15_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11104_11_gram15_left : Option (Grid 12) := box11104_11_gram15_leftRows.map Grid.ofRows
private theorem box11104_11_gram15_left_eq : splitChild? row11104Orientation.signs box11104_11_gram15_run0 0 0 3 4 (35326874886678) false = box11104_11_gram15_left := by decide +kernel

private def box11104_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram15_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11104_11_gram15_right : Option (Grid 12) := box11104_11_gram15_rightRows.map Grid.ofRows
private theorem box11104_11_gram15_right_eq : splitChild? row11104Orientation.signs box11104_11_gram15_run0 0 0 3 4 (35326874886678) true = box11104_11_gram15_right := by decide +kernel

private def box11104_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram15_left.bind (run row11104Orientation.signs 32 0x5432324054ba42a5b483b57375635463a2436532752132602140a37675a4a674849354637263426351634063653260313260a7b9b397976493647463716361436043a34140317430))).map Grid.toRows)
private def box11104_11_gram16_run0 : Option (Grid 12) := box11104_11_gram16_run0Rows.map Grid.ofRows
private theorem box11104_11_gram16_run0_eq : (box11104_11_gram15_left.bind (run row11104Orientation.signs 32 0x5432324054ba42a5b483b57375635463a2436532752132602140a37675a4a674849354637263426351634063653260313260a7b9b397976493647463716361436043a34140317430)) = box11104_11_gram16_run0 := by decide +kernel

private def box11104_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram16_run0.bind (run row11104Orientation.signs 4 0x5432324054ba42a5))).map Grid.toRows)
private def box11104_11_gram16_run32 : Option (Grid 12) := box11104_11_gram16_run32Rows.map Grid.ofRows
private theorem box11104_11_gram16_run32_eq : (box11104_11_gram16_run0.bind (run row11104Orientation.signs 4 0x5432324054ba42a5)) = box11104_11_gram16_run32 := by decide +kernel

private theorem box11104_11_gram16_run : box11104_11_gram15_left.bind (run row11104Orientation.signs 36 0x5432324054ba42a5b483b57375635463a2436532752132602140a37675a4a674849354637263426351634063653260313260a7b9b397976493647463716361436043a34140317430) = box11104_11_gram16_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x5432324054ba42a5b483b57375635463a2436532752132602140a37675a4a674849354637263426351634063653260313260a7b9b397976493647463716361436043a34140317430 box11104_11_gram16_run0_eq (box11104_11_gram16_run32_eq)

def box11104_11_gram16 : Tree 12 := .close 36 0x5432324054ba42a5b483b57375635463a2436532752132602140a37675a4a674849354637263426351634063653260313260a7b9b397976493647463716361436043a34140317430
private theorem box11104_11_gram16_checked : box11104_11_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram16_run (by decide +kernel)

private def box11104_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram15_right.bind (run row11104Orientation.signs 21 0x75a4a76475635463a653754365325432a3413240a7b9a197a376a6749764746342637163614340317430))).map Grid.toRows)
private def box11104_11_gram17_run0 : Option (Grid 12) := box11104_11_gram17_run0Rows.map Grid.ofRows
private theorem box11104_11_gram17_run0_eq : (box11104_11_gram15_right.bind (run row11104Orientation.signs 21 0x75a4a76475635463a653754365325432a3413240a7b9a197a376a6749764746342637163614340317430)) = box11104_11_gram17_run0 := by decide +kernel

private theorem box11104_11_gram17_run : box11104_11_gram15_right.bind (run row11104Orientation.signs 21 0x75a4a76475635463a653754365325432a3413240a7b9a197a376a6749764746342637163614340317430) = box11104_11_gram17_run0 :=
  box11104_11_gram17_run0_eq

def box11104_11_gram17 : Tree 12 := .close 21 0x75a4a76475635463a653754365325432a3413240a7b9a197a376a6749764746342637163614340317430
private theorem box11104_11_gram17_checked : box11104_11_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram17_run (by decide +kernel)

def box11104_11_gram15 : Tree 12 := .split 8 0x70637562653260313260726360433260 3 4 (35326874886678) box11104_11_gram16 box11104_11_gram17
private theorem box11104_11_gram15_checked : box11104_11_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram15_run box11104_11_gram15_left_eq box11104_11_gram15_right_eq box11104_11_gram16_checked box11104_11_gram17_checked

def box11104_11_gram11 : Tree 12 := .split 3 0x603165434031 3 6 (57936163672557) box11104_11_gram12 box11104_11_gram15
private theorem box11104_11_gram11_checked : box11104_11_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram11_run box11104_11_gram11_left_eq box11104_11_gram11_right_eq box11104_11_gram12_checked box11104_11_gram15_checked

private def box11104_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram10_right.bind (run row11104Orientation.signs 27 0x804384908043849080438490804384908043753275618490324072634263516390437562653232407430b39793647063604390414031))).map Grid.toRows)
private def box11104_11_gram18_run0 : Option (Grid 12) := box11104_11_gram18_run0Rows.map Grid.ofRows
private theorem box11104_11_gram18_run0_eq : (box11104_11_gram10_right.bind (run row11104Orientation.signs 27 0x804384908043849080438490804384908043753275618490324072634263516390437562653232407430b39793647063604390414031)) = box11104_11_gram18_run0 := by decide +kernel

private theorem box11104_11_gram18_run : box11104_11_gram10_right.bind (run row11104Orientation.signs 27 0x804384908043849080438490804384908043753275618490324072634263516390437562653232407430b39793647063604390414031) = box11104_11_gram18_run0 :=
  box11104_11_gram18_run0_eq

private def box11104_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram18_run0 0 0 3 6 (57936163672557) false).map Grid.toRows)
private def box11104_11_gram18_left : Option (Grid 12) := box11104_11_gram18_leftRows.map Grid.ofRows
private theorem box11104_11_gram18_left_eq : splitChild? row11104Orientation.signs box11104_11_gram18_run0 0 0 3 6 (57936163672557) false = box11104_11_gram18_left := by decide +kernel

private def box11104_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram18_run0 0 0 3 6 (57936163672557) true).map Grid.toRows)
private def box11104_11_gram18_right : Option (Grid 12) := box11104_11_gram18_rightRows.map Grid.ofRows
private theorem box11104_11_gram18_right_eq : splitChild? row11104Orientation.signs box11104_11_gram18_run0 0 0 3 6 (57936163672557) true = box11104_11_gram18_right := by decide +kernel

private def box11104_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram18_left.bind (run row11104Orientation.signs 20 0x42a5a274a764546372634263a6536532a3413240a7b9a376a17575a4a67497647563746354634263))).map Grid.toRows)
private def box11104_11_gram19_run0 : Option (Grid 12) := box11104_11_gram19_run0Rows.map Grid.ofRows
private theorem box11104_11_gram19_run0_eq : (box11104_11_gram18_left.bind (run row11104Orientation.signs 20 0x42a5a274a764546372634263a6536532a3413240a7b9a376a17575a4a67497647563746354634263)) = box11104_11_gram19_run0 := by decide +kernel

private theorem box11104_11_gram19_run : box11104_11_gram18_left.bind (run row11104Orientation.signs 20 0x42a5a274a764546372634263a6536532a3413240a7b9a376a17575a4a67497647563746354634263) = box11104_11_gram19_run0 :=
  box11104_11_gram19_run0_eq

def box11104_11_gram19 : Tree 12 := .close 20 0x42a5a274a764546372634263a6536532a3413240a7b9a376a17575a4a67497647563746354634263
private theorem box11104_11_gram19_checked : box11104_11_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram19_run (by decide +kernel)

private def box11104_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram18_right.bind (run row11104Orientation.signs 32 0xa543a352a342543254ba5376b4a542a5a375a275327575a4a274a764b5737563546372634263a653a2536532a341b4803240a7b9b397b097a376a17575a4a6749764a254b073756374635463426351637063604365328490))).map Grid.toRows)
private def box11104_11_gram20_run0 : Option (Grid 12) := box11104_11_gram20_run0Rows.map Grid.ofRows
private theorem box11104_11_gram20_run0_eq : (box11104_11_gram18_right.bind (run row11104Orientation.signs 32 0xa543a352a342543254ba5376b4a542a5a375a275327575a4a274a764b5737563546372634263a653a2536532a341b4803240a7b9b397b097a376a17575a4a6749764a254b073756374635463426351637063604365328490)) = box11104_11_gram20_run0 := by decide +kernel

private def box11104_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram20_run0.bind (run row11104Orientation.signs 12 0xa543a352a342543254ba5376b4a542a5a375a275327575a4))).map Grid.toRows)
private def box11104_11_gram20_run32 : Option (Grid 12) := box11104_11_gram20_run32Rows.map Grid.ofRows
private theorem box11104_11_gram20_run32_eq : (box11104_11_gram20_run0.bind (run row11104Orientation.signs 12 0xa543a352a342543254ba5376b4a542a5a375a275327575a4)) = box11104_11_gram20_run32 := by decide +kernel

private theorem box11104_11_gram20_run : box11104_11_gram18_right.bind (run row11104Orientation.signs 44 0xa543a352a342543254ba5376b4a542a5a375a275327575a4a274a764b5737563546372634263a653a2536532a341b4803240a7b9b397b097a376a17575a4a6749764a254b073756374635463426351637063604365328490) = box11104_11_gram20_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0xa543a352a342543254ba5376b4a542a5a375a275327575a4a274a764b5737563546372634263a653a2536532a341b4803240a7b9b397b097a376a17575a4a6749764a254b073756374635463426351637063604365328490 box11104_11_gram20_run0_eq (box11104_11_gram20_run32_eq)

def box11104_11_gram20 : Tree 12 := .close 44 0xa543a352a342543254ba5376b4a542a5a375a275327575a4a274a764b5737563546372634263a653a2536532a341b4803240a7b9b397b097a376a17575a4a6749764a254b073756374635463426351637063604365328490
private theorem box11104_11_gram20_checked : box11104_11_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram20_run (by decide +kernel)

def box11104_11_gram18 : Tree 12 := .split 27 0x804384908043849080438490804384908043753275618490324072634263516390437562653232407430b39793647063604390414031 3 6 (57936163672557) box11104_11_gram19 box11104_11_gram20
private theorem box11104_11_gram18_checked : box11104_11_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram18_run box11104_11_gram18_left_eq box11104_11_gram18_right_eq box11104_11_gram19_checked box11104_11_gram20_checked

def box11104_11_gram10 : Tree 12 := .split 0 0x0 3 4 (45157779368258) box11104_11_gram11 box11104_11_gram18
private theorem box11104_11_gram10_checked : box11104_11_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram10_run box11104_11_gram10_left_eq box11104_11_gram10_right_eq box11104_11_gram11_checked box11104_11_gram18_checked

def box11104_11_gram4 : Tree 12 := .split 0 0x0 3 6 (47122765916737) box11104_11_gram5 box11104_11_gram10
private theorem box11104_11_gram4_checked : box11104_11_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram4_run box11104_11_gram4_left_eq box11104_11_gram4_right_eq box11104_11_gram5_checked box11104_11_gram10_checked

private def box11104_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram3_right.bind (run row11104Orientation.signs 3 0x3240a3424031))).map Grid.toRows)
private def box11104_11_gram21_run0 : Option (Grid 12) := box11104_11_gram21_run0Rows.map Grid.ofRows
private theorem box11104_11_gram21_run0_eq : (box11104_11_gram3_right.bind (run row11104Orientation.signs 3 0x3240a3424031)) = box11104_11_gram21_run0 := by decide +kernel

private theorem box11104_11_gram21_run : box11104_11_gram3_right.bind (run row11104Orientation.signs 3 0x3240a3424031) = box11104_11_gram21_run0 :=
  box11104_11_gram21_run0_eq

private def box11104_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram21_run0 0 0 3 6 (47122765916737) false).map Grid.toRows)
private def box11104_11_gram21_left : Option (Grid 12) := box11104_11_gram21_leftRows.map Grid.ofRows
private theorem box11104_11_gram21_left_eq : splitChild? row11104Orientation.signs box11104_11_gram21_run0 0 0 3 6 (47122765916737) false = box11104_11_gram21_left := by decide +kernel

private def box11104_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram21_run0 0 0 3 6 (47122765916737) true).map Grid.toRows)
private def box11104_11_gram21_right : Option (Grid 12) := box11104_11_gram21_rightRows.map Grid.ofRows
private theorem box11104_11_gram21_right_eq : splitChild? row11104Orientation.signs box11104_11_gram21_run0 0 0 3 6 (47122765916737) true = box11104_11_gram21_right := by decide +kernel

private def box11104_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram21_left.bind (run row11104Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11104_11_gram22_run0 : Option (Grid 12) := box11104_11_gram22_run0Rows.map Grid.ofRows
private theorem box11104_11_gram22_run0_eq : (box11104_11_gram21_left.bind (run row11104Orientation.signs 1 0x9364)) = box11104_11_gram22_run0 := by decide +kernel

private theorem box11104_11_gram22_run : box11104_11_gram21_left.bind (run row11104Orientation.signs 1 0x9364) = box11104_11_gram22_run0 :=
  box11104_11_gram22_run0_eq

private def box11104_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram22_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11104_11_gram22_left : Option (Grid 12) := box11104_11_gram22_leftRows.map Grid.ofRows
private theorem box11104_11_gram22_left_eq : splitChild? row11104Orientation.signs box11104_11_gram22_run0 0 0 3 4 (84481397294578) false = box11104_11_gram22_left := by decide +kernel

private def box11104_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram22_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11104_11_gram22_right : Option (Grid 12) := box11104_11_gram22_rightRows.map Grid.ofRows
private theorem box11104_11_gram22_right_eq : splitChild? row11104Orientation.signs box11104_11_gram22_run0 0 0 3 4 (84481397294578) true = box11104_11_gram22_right := by decide +kernel

private def box11104_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram22_left.bind (run row11104Orientation.signs 32 0xa073a352a342a042a240a7b9a0b9a964a653a253a643a342a042a3b7a764a653a253a3426532a3403240a0b9a097b0734263a253904332407430b397a265a364936442637063a65360436532a341a041904140313240))).map Grid.toRows)
private def box11104_11_gram23_run0 : Option (Grid 12) := box11104_11_gram23_run0Rows.map Grid.ofRows
private theorem box11104_11_gram23_run0_eq : (box11104_11_gram22_left.bind (run row11104Orientation.signs 32 0xa073a352a342a042a240a7b9a0b9a964a653a253a643a342a042a3b7a764a653a253a3426532a3403240a0b9a097b0734263a253904332407430b397a265a364936442637063a65360436532a341a041904140313240)) = box11104_11_gram23_run0 := by decide +kernel

private def box11104_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram23_run0.bind (run row11104Orientation.signs 11 0xa073a352a342a042a240a7b9a0b9a964a653a253a643))).map Grid.toRows)
private def box11104_11_gram23_run32 : Option (Grid 12) := box11104_11_gram23_run32Rows.map Grid.ofRows
private theorem box11104_11_gram23_run32_eq : (box11104_11_gram23_run0.bind (run row11104Orientation.signs 11 0xa073a352a342a042a240a7b9a0b9a964a653a253a643)) = box11104_11_gram23_run32 := by decide +kernel

private theorem box11104_11_gram23_run : box11104_11_gram22_left.bind (run row11104Orientation.signs 43 0xa073a352a342a042a240a7b9a0b9a964a653a253a643a342a042a3b7a764a653a253a3426532a3403240a0b9a097b0734263a253904332407430b397a265a364936442637063a65360436532a341a041904140313240) = box11104_11_gram23_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0xa073a352a342a042a240a7b9a0b9a964a653a253a643a342a042a3b7a764a653a253a3426532a3403240a0b9a097b0734263a253904332407430b397a265a364936442637063a65360436532a341a041904140313240 box11104_11_gram23_run0_eq (box11104_11_gram23_run32_eq)

def box11104_11_gram23 : Tree 12 := .close 43 0xa073a352a342a042a240a7b9a0b9a964a653a253a643a342a042a3b7a764a653a253a3426532a3403240a0b9a097b0734263a253904332407430b397a265a364936442637063a65360436532a341a041904140313240
private theorem box11104_11_gram23_checked : box11104_11_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram23_run (by decide +kernel)

private def box11104_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram22_right.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253804390626032a3418490a34072403240a140a097b073726342639243a04390438043a34184903240a1407430b397a09793647063845390436043a04190414031))).map Grid.toRows)
private def box11104_11_gram24_run0 : Option (Grid 12) := box11104_11_gram24_run0Rows.map Grid.ofRows
private theorem box11104_11_gram24_run0_eq : (box11104_11_gram22_right.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253804390626032a3418490a34072403240a140a097b073726342639243a04390438043a34184903240a1407430b397a09793647063845390436043a04190414031)) = box11104_11_gram24_run0 := by decide +kernel

private def box11104_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram24_run0.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253))).map Grid.toRows)
private def box11104_11_gram24_run32 : Option (Grid 12) := box11104_11_gram24_run32Rows.map Grid.ofRows
private theorem box11104_11_gram24_run32_eq : (box11104_11_gram24_run0.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253)) = box11104_11_gram24_run32 := by decide +kernel

private def box11104_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram24_run32.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a632))).map Grid.toRows)
private def box11104_11_gram24_run64 : Option (Grid 12) := box11104_11_gram24_run64Rows.map Grid.ofRows
private theorem box11104_11_gram24_run64_eq : (box11104_11_gram24_run32.bind (run row11104Orientation.signs 32 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a632)) = box11104_11_gram24_run64 := by decide +kernel

private def box11104_11_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram24_run64.bind (run row11104Orientation.signs 19 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a285))).map Grid.toRows)
private def box11104_11_gram24_run96 : Option (Grid 12) := box11104_11_gram24_run96Rows.map Grid.ofRows
private theorem box11104_11_gram24_run96_eq : (box11104_11_gram24_run64.bind (run row11104Orientation.signs 19 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a285)) = box11104_11_gram24_run96 := by decide +kernel

private theorem box11104_11_gram24_run : box11104_11_gram22_right.bind (run row11104Orientation.signs 115 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253804390626032a3418490a34072403240a140a097b073726342639243a04390438043a34184903240a1407430b397a09793647063845390436043a04190414031) = box11104_11_gram24_run96 :=
  run_from_eq row11104Orientation.signs 32 83 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253804390626032a3418490a34072403240a140a097b073726342639243a04390438043a34184903240a1407430b397a09793647063845390436043a04190414031 box11104_11_gram24_run0_eq (run_from_eq row11104Orientation.signs 32 51 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253 box11104_11_gram24_run32_eq (run_from_eq row11104Orientation.signs 32 19 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a632 box11104_11_gram24_run64_eq (box11104_11_gram24_run96_eq)))

def box11104_11_gram24 : Tree 12 := .close 115 0x60b7b6a7b6a4b0a47063a653a342a042a632b4a042a0a790b480a340a240a7b9b0a9a097a28560a4a964b073a6538243b3a29062a342a042a6326532a7908490a840a340b240a24082403240a7b9a097b2a4a964a7644263a653a25392439062a342a042a63260328490b480a340a240a7b9b0a9a097a964a764a653a2539062a342a042a6323240a7b9a9644263a653a25392438043a342a632653284903240b2734263a253804390626032a3418490a34072403240a140a097b073726342639243a04390438043a34184903240a1407430b397a09793647063845390436043a04190414031
private theorem box11104_11_gram24_checked : box11104_11_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram24_run (by decide +kernel)

def box11104_11_gram22 : Tree 12 := .split 1 0x9364 3 4 (84481397294578) box11104_11_gram23 box11104_11_gram24
private theorem box11104_11_gram22_checked : box11104_11_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram22_run box11104_11_gram22_left_eq box11104_11_gram22_right_eq box11104_11_gram23_checked box11104_11_gram24_checked

private def box11104_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram21_right.bind (run row11104Orientation.signs 4 0x9243936292439364))).map Grid.toRows)
private def box11104_11_gram25_run0 : Option (Grid 12) := box11104_11_gram25_run0Rows.map Grid.ofRows
private theorem box11104_11_gram25_run0_eq : (box11104_11_gram21_right.bind (run row11104Orientation.signs 4 0x9243936292439364)) = box11104_11_gram25_run0 := by decide +kernel

private theorem box11104_11_gram25_run : box11104_11_gram21_right.bind (run row11104Orientation.signs 4 0x9243936292439364) = box11104_11_gram25_run0 :=
  box11104_11_gram25_run0_eq

private def box11104_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram25_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11104_11_gram25_left : Option (Grid 12) := box11104_11_gram25_leftRows.map Grid.ofRows
private theorem box11104_11_gram25_left_eq : splitChild? row11104Orientation.signs box11104_11_gram25_run0 0 0 3 4 (84481397294578) false = box11104_11_gram25_left := by decide +kernel

private def box11104_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_11_gram25_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11104_11_gram25_right : Option (Grid 12) := box11104_11_gram25_rightRows.map Grid.ofRows
private theorem box11104_11_gram25_right_eq : splitChild? row11104Orientation.signs box11104_11_gram25_run0 0 0 3 4 (84481397294578) true = box11104_11_gram25_right := by decide +kernel

private def box11104_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram25_left.bind (run row11104Orientation.signs 32 0xa372a342a240a7b9a097a96472a37263a653a253a643a372a342a042a7326532324072634263a253a342a253a342a253a341a3403240a197a09791439043936442637063a2436032a341a041904140313240))).map Grid.toRows)
private def box11104_11_gram26_run0 : Option (Grid 12) := box11104_11_gram26_run0Rows.map Grid.ofRows
private theorem box11104_11_gram26_run0_eq : (box11104_11_gram25_left.bind (run row11104Orientation.signs 32 0xa372a342a240a7b9a097a96472a37263a653a253a643a372a342a042a7326532324072634263a253a342a253a342a253a341a3403240a197a09791439043936442637063a2436032a341a041904140313240)) = box11104_11_gram26_run0 := by decide +kernel

private def box11104_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram26_run0.bind (run row11104Orientation.signs 9 0xa372a342a240a7b9a097a96472a37263a653))).map Grid.toRows)
private def box11104_11_gram26_run32 : Option (Grid 12) := box11104_11_gram26_run32Rows.map Grid.ofRows
private theorem box11104_11_gram26_run32_eq : (box11104_11_gram26_run0.bind (run row11104Orientation.signs 9 0xa372a342a240a7b9a097a96472a37263a653)) = box11104_11_gram26_run32 := by decide +kernel

private theorem box11104_11_gram26_run : box11104_11_gram25_left.bind (run row11104Orientation.signs 41 0xa372a342a240a7b9a097a96472a37263a653a253a643a372a342a042a7326532324072634263a253a342a253a342a253a341a3403240a197a09791439043936442637063a2436032a341a041904140313240) = box11104_11_gram26_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0xa372a342a240a7b9a097a96472a37263a653a253a643a372a342a042a7326532324072634263a253a342a253a342a253a341a3403240a197a09791439043936442637063a2436032a341a041904140313240 box11104_11_gram26_run0_eq (box11104_11_gram26_run32_eq)

def box11104_11_gram26 : Tree 12 := .close 41 0xa372a342a240a7b9a097a96472a37263a653a253a643a372a342a042a7326532324072634263a253a342a253a342a253a341a3403240a197a09791439043936442637063a2436032a341a041904140313240
private theorem box11104_11_gram26_checked : box11104_11_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box11104_11_gram26_run (by decide +kernel)

private def box11104_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram25_right.bind (run row11104Orientation.signs 32 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a3403240b097a0979264b07372634263a253a043904380439062a3426032a3413240b397a19793649264a25454634263706384539243914360439362603240313240))).map Grid.toRows)
private def box11104_11_gram27_run0 : Option (Grid 12) := box11104_11_gram27_run0Rows.map Grid.ofRows
private theorem box11104_11_gram27_run0_eq : (box11104_11_gram25_right.bind (run row11104Orientation.signs 32 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a3403240b097a0979264b07372634263a253a043904380439062a3426032a3413240b397a19793649264a25454634263706384539243914360439362603240313240)) = box11104_11_gram27_run0 := by decide +kernel

private def box11104_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram27_run0.bind (run row11104Orientation.signs 32 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a340))).map Grid.toRows)
private def box11104_11_gram27_run32 : Option (Grid 12) := box11104_11_gram27_run32Rows.map Grid.ofRows
private theorem box11104_11_gram27_run32_eq : (box11104_11_gram27_run0.bind (run row11104Orientation.signs 32 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a340)) = box11104_11_gram27_run32 := by decide +kernel

private def box11104_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_11_gram27_run32.bind (run row11104Orientation.signs 27 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a964))).map Grid.toRows)
private def box11104_11_gram27_run64 : Option (Grid 12) := box11104_11_gram27_run64Rows.map Grid.ofRows
private theorem box11104_11_gram27_run64_eq : (box11104_11_gram27_run32.bind (run row11104Orientation.signs 27 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a964)) = box11104_11_gram27_run64 := by decide +kernel

private theorem box11104_11_gram27_run : box11104_11_gram25_right.bind (run row11104Orientation.signs 91 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a3403240b097a0979264b07372634263a253a043904380439062a3426032a3413240b397a19793649264a25454634263706384539243914360439362603240313240) = box11104_11_gram27_run64 :=
  run_from_eq row11104Orientation.signs 32 59 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a3403240b097a0979264b07372634263a253a043904380439062a3426032a3413240b397a19793649264a25454634263706384539243914360439362603240313240 box11104_11_gram27_run0_eq (run_from_eq row11104Orientation.signs 32 27 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a340 box11104_11_gram27_run32_eq (box11104_11_gram27_run64_eq))

def box11104_11_gram27 : Tree 12 := .close 91 0x74b2b4a274a2743070a9b2a4a964b2737263a653a253b3a2a3729062a342a042a732a632b480a2403240a7b9b0a9a097b2a5b584a9649264b27372634263a653a2538043a342a042a732a63265328490b480a340a2403240b3a9b0a9a0974263a253804393629062a342a042a732543260328490a3403240b097a0979264b07372634263a253a043904380439062a3426032a3413240b397a19793649264a25454634263706384539243914360439362603240313240
private theorem box11104_11_gram27_checked : box11104_11_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box11104_11_gram27_run (by decide +kernel)

def box11104_11_gram25 : Tree 12 := .split 4 0x9243936292439364 3 4 (84481397294578) box11104_11_gram26 box11104_11_gram27
private theorem box11104_11_gram25_checked : box11104_11_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram25_run box11104_11_gram25_left_eq box11104_11_gram25_right_eq box11104_11_gram26_checked box11104_11_gram27_checked

def box11104_11_gram21 : Tree 12 := .split 3 0x3240a3424031 3 6 (47122765916737) box11104_11_gram22 box11104_11_gram25
private theorem box11104_11_gram21_checked : box11104_11_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_11_gram21_run box11104_11_gram21_left_eq box11104_11_gram21_right_eq box11104_11_gram22_checked box11104_11_gram25_checked

def box11104_11_gram3 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11104_11_gram4 box11104_11_gram21
theorem box11104_11_gram3_checked : box11104_11_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_11_gram3_run box11104_11_gram3_left_eq box11104_11_gram3_right_eq box11104_11_gram4_checked box11104_11_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
