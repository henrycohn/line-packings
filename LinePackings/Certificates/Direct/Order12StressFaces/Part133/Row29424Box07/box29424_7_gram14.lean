module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

/-! # Gram checks for row 29424 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram13_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_7_gram14_run0 : Option (Grid 12) := box29424_7_gram14_run0Rows.map Grid.ofRows
private theorem box29424_7_gram14_run0_eq : (box29424_7_gram13_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_7_gram14_run0 := by decide +kernel

private theorem box29424_7_gram14_run : box29424_7_gram13_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_7_gram14_run0 :=
  box29424_7_gram14_run0_eq

private def box29424_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram14_run0 0 0 2 4 (-138689645219684) false).map Grid.toRows)
private def box29424_7_gram14_left : Option (Grid 12) := box29424_7_gram14_leftRows.map Grid.ofRows
private theorem box29424_7_gram14_left_eq : splitChild? row29424Orientation.signs box29424_7_gram14_run0 0 0 2 4 (-138689645219684) false = box29424_7_gram14_left := by decide +kernel

private def box29424_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram14_run0 0 0 2 4 (-138689645219684) true).map Grid.toRows)
private def box29424_7_gram14_right : Option (Grid 12) := box29424_7_gram14_rightRows.map Grid.ofRows
private theorem box29424_7_gram14_right_eq : splitChild? row29424Orientation.signs box29424_7_gram14_run0 0 0 2 4 (-138689645219684) true = box29424_7_gram14_right := by decide +kernel

private def box29424_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram14_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_7_gram15_run0 : Option (Grid 12) := box29424_7_gram15_run0Rows.map Grid.ofRows
private theorem box29424_7_gram15_run0_eq : (box29424_7_gram14_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_7_gram15_run0 := by decide +kernel

private theorem box29424_7_gram15_run : box29424_7_gram14_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_7_gram15_run0 :=
  box29424_7_gram15_run0_eq

def box29424_7_gram15 : Tree 12 := .close 1 0x4120
private theorem box29424_7_gram15_checked : box29424_7_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram15_run (by decide +kernel)

private def box29424_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram14_right.bind (run row29424Orientation.signs 9 0x973173407082847287408472876484727642))).map Grid.toRows)
private def box29424_7_gram16_run0 : Option (Grid 12) := box29424_7_gram16_run0Rows.map Grid.ofRows
private theorem box29424_7_gram16_run0_eq : (box29424_7_gram14_right.bind (run row29424Orientation.signs 9 0x973173407082847287408472876484727642)) = box29424_7_gram16_run0 := by decide +kernel

private theorem box29424_7_gram16_run : box29424_7_gram14_right.bind (run row29424Orientation.signs 9 0x973173407082847287408472876484727642) = box29424_7_gram16_run0 :=
  box29424_7_gram16_run0_eq

private def box29424_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram16_run0 0 0 0 8 (142630659617778) false).map Grid.toRows)
private def box29424_7_gram16_left : Option (Grid 12) := box29424_7_gram16_leftRows.map Grid.ofRows
private theorem box29424_7_gram16_left_eq : splitChild? row29424Orientation.signs box29424_7_gram16_run0 0 0 0 8 (142630659617778) false = box29424_7_gram16_left := by decide +kernel

private def box29424_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram16_run0 0 0 0 8 (142630659617778) true).map Grid.toRows)
private def box29424_7_gram16_right : Option (Grid 12) := box29424_7_gram16_rightRows.map Grid.ofRows
private theorem box29424_7_gram16_right_eq : splitChild? row29424Orientation.signs box29424_7_gram16_run0 0 0 0 8 (142630659617778) true = box29424_7_gram16_right := by decide +kernel

private def box29424_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram16_left.bind (run row29424Orientation.signs 32 0x7140a084a47084707082a4718740a098a186a6846084617421749043a682a0827082867275417621948084703270874073407140a2879083708287408340814081308420))).map Grid.toRows)
private def box29424_7_gram17_run0 : Option (Grid 12) := box29424_7_gram17_run0Rows.map Grid.ofRows
private theorem box29424_7_gram17_run0_eq : (box29424_7_gram16_left.bind (run row29424Orientation.signs 32 0x7140a084a47084707082a4718740a098a186a6846084617421749043a682a0827082867275417621948084703270874073407140a2879083708287408340814081308420)) = box29424_7_gram17_run0 := by decide +kernel

private def box29424_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram17_run0.bind (run row29424Orientation.signs 2 0x7140a084))).map Grid.toRows)
private def box29424_7_gram17_run32 : Option (Grid 12) := box29424_7_gram17_run32Rows.map Grid.ofRows
private theorem box29424_7_gram17_run32_eq : (box29424_7_gram17_run0.bind (run row29424Orientation.signs 2 0x7140a084)) = box29424_7_gram17_run32 := by decide +kernel

private theorem box29424_7_gram17_run : box29424_7_gram16_left.bind (run row29424Orientation.signs 34 0x7140a084a47084707082a4718740a098a186a6846084617421749043a682a0827082867275417621948084703270874073407140a2879083708287408340814081308420) = box29424_7_gram17_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0x7140a084a47084707082a4718740a098a186a6846084617421749043a682a0827082867275417621948084703270874073407140a2879083708287408340814081308420 box29424_7_gram17_run0_eq (box29424_7_gram17_run32_eq)

private def box29424_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram17_run32 0 0 2 4 (-120452862270702) false).map Grid.toRows)
private def box29424_7_gram17_left : Option (Grid 12) := box29424_7_gram17_leftRows.map Grid.ofRows
private theorem box29424_7_gram17_left_eq : splitChild? row29424Orientation.signs box29424_7_gram17_run32 0 0 2 4 (-120452862270702) false = box29424_7_gram17_left := by decide +kernel

private def box29424_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram17_run32 0 0 2 4 (-120452862270702) true).map Grid.toRows)
private def box29424_7_gram17_right : Option (Grid 12) := box29424_7_gram17_rightRows.map Grid.ofRows
private theorem box29424_7_gram17_right_eq : splitChild? row29424Orientation.signs box29424_7_gram17_run32 0 0 2 4 (-120452862270702) true = box29424_7_gram17_right := by decide +kernel

private def box29424_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram17_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3b192a372913254819281b261a3704270327073408140714052a885a7a287a087b1656584a38461742174876476827082867284727162706276428042604291329281862184708740324081408420))).map Grid.toRows)
private def box29424_7_gram18_run0 : Option (Grid 12) := box29424_7_gram18_run0Rows.map Grid.ofRows
private theorem box29424_7_gram18_run0_eq : (box29424_7_gram17_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3b192a372913254819281b261a3704270327073408140714052a885a7a287a087b1656584a38461742174876476827082867284727162706276428042604291329281862184708740324081408420)) = box29424_7_gram18_run0 := by decide +kernel

private def box29424_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram18_run0.bind (run row29424Orientation.signs 11 0x21b55284217452a3b192a372913254819281b261a370))).map Grid.toRows)
private def box29424_7_gram18_run32 : Option (Grid 12) := box29424_7_gram18_run32Rows.map Grid.ofRows
private theorem box29424_7_gram18_run32_eq : (box29424_7_gram18_run0.bind (run row29424Orientation.signs 11 0x21b55284217452a3b192a372913254819281b261a370)) = box29424_7_gram18_run32 := by decide +kernel

private theorem box29424_7_gram18_run : box29424_7_gram17_left.bind (run row29424Orientation.signs 43 0x21b55284217452a3b192a372913254819281b261a3704270327073408140714052a885a7a287a087b1656584a38461742174876476827082867284727162706276428042604291329281862184708740324081408420) = box29424_7_gram18_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0x21b55284217452a3b192a372913254819281b261a3704270327073408140714052a885a7a287a087b1656584a38461742174876476827082867284727162706276428042604291329281862184708740324081408420 box29424_7_gram18_run0_eq (box29424_7_gram18_run32_eq)

def box29424_7_gram18 : Tree 12 := .close 43 0x21b55284217452a3b192a372913254819281b261a3704270327073408140714052a885a7a287a087b1656584a38461742174876476827082867284727162706276428042604291329281862184708740324081408420
private theorem box29424_7_gram18_checked : box29424_7_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram18_run (by decide +kernel)

private def box29424_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram17_right.bind (run row29424Orientation.signs 29 0xa470b76390439421b396973291329681928154719621632181408120a084a6746174708286728472b7628742764291329281b261a47032402140))).map Grid.toRows)
private def box29424_7_gram19_run0 : Option (Grid 12) := box29424_7_gram19_run0Rows.map Grid.ofRows
private theorem box29424_7_gram19_run0_eq : (box29424_7_gram17_right.bind (run row29424Orientation.signs 29 0xa470b76390439421b396973291329681928154719621632181408120a084a6746174708286728472b7628742764291329281b261a47032402140)) = box29424_7_gram19_run0 := by decide +kernel

private theorem box29424_7_gram19_run : box29424_7_gram17_right.bind (run row29424Orientation.signs 29 0xa470b76390439421b396973291329681928154719621632181408120a084a6746174708286728472b7628742764291329281b261a47032402140) = box29424_7_gram19_run0 :=
  box29424_7_gram19_run0_eq

private def box29424_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram19_run0 0 0 0 8 (131945207821745) false).map Grid.toRows)
private def box29424_7_gram19_left : Option (Grid 12) := box29424_7_gram19_leftRows.map Grid.ofRows
private theorem box29424_7_gram19_left_eq : splitChild? row29424Orientation.signs box29424_7_gram19_run0 0 0 0 8 (131945207821745) false = box29424_7_gram19_left := by decide +kernel

private def box29424_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram19_run0 0 0 0 8 (131945207821745) true).map Grid.toRows)
private def box29424_7_gram19_right : Option (Grid 12) := box29424_7_gram19_rightRows.map Grid.ofRows
private theorem box29424_7_gram19_right_eq : splitChild? row29424Orientation.signs box29424_7_gram19_run0 0 0 0 8 (131945207821745) true = box29424_7_gram19_right := by decide +kernel

private def box29424_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram19_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639672a370b397a186a684a0846174b7639732913296819281a0519780a47073407140a098b397a386a18650a4a684a084904370829732913292818621978094808740814084208120))).map Grid.toRows)
private def box29424_7_gram20_run0 : Option (Grid 12) := box29424_7_gram20_run0Rows.map Grid.ofRows
private theorem box29424_7_gram20_run0_eq : (box29424_7_gram19_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639672a370b397a186a684a0846174b7639732913296819281a0519780a47073407140a098b397a386a18650a4a684a084904370829732913292818621978094808740814084208120)) = box29424_7_gram20_run0 := by decide +kernel

private def box29424_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram20_run0.bind (run row29424Orientation.signs 9 0x91b6b1a5ba73ba63b7639672a370b397a186))).map Grid.toRows)
private def box29424_7_gram20_run32 : Option (Grid 12) := box29424_7_gram20_run32Rows.map Grid.ofRows
private theorem box29424_7_gram20_run32_eq : (box29424_7_gram20_run0.bind (run row29424Orientation.signs 9 0x91b6b1a5ba73ba63b7639672a370b397a186)) = box29424_7_gram20_run32 := by decide +kernel

private theorem box29424_7_gram20_run : box29424_7_gram19_left.bind (run row29424Orientation.signs 41 0x91b6b1a5ba73ba63b7639672a370b397a186a684a0846174b7639732913296819281a0519780a47073407140a098b397a386a18650a4a684a084904370829732913292818621978094808740814084208120) = box29424_7_gram20_run32 :=
  run_from_eq row29424Orientation.signs 32 9 0x91b6b1a5ba73ba63b7639672a370b397a186a684a0846174b7639732913296819281a0519780a47073407140a098b397a386a18650a4a684a084904370829732913292818621978094808740814084208120 box29424_7_gram20_run0_eq (box29424_7_gram20_run32_eq)

def box29424_7_gram20 : Tree 12 := .close 41 0x91b6b1a5ba73ba63b7639672a370b397a186a684a0846174b7639732913296819281a0519780a47073407140a098b397a386a18650a4a684a084904370829732913292818621978094808740814084208120
private theorem box29424_7_gram20_checked : box29424_7_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram20_run (by decide +kernel)

private def box29424_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram19_right.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b763904370829732968192815471942163219780a970a470874073407140a098b396a0846174904370829732913296819281962194219780a47087407140a098a0847082913292818740834081408320))).map Grid.toRows)
private def box29424_7_gram21_run0 : Option (Grid 12) := box29424_7_gram21_run0Rows.map Grid.ofRows
private theorem box29424_7_gram21_run0_eq : (box29424_7_gram19_right.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b763904370829732968192815471942163219780a970a470874073407140a098b396a0846174904370829732913296819281962194219780a47087407140a098a0847082913292818740834081408320)) = box29424_7_gram21_run0 := by decide +kernel

private def box29424_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram21_run0.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b7639043708297329681928154719421))).map Grid.toRows)
private def box29424_7_gram21_run32 : Option (Grid 12) := box29424_7_gram21_run32Rows.map Grid.ofRows
private theorem box29424_7_gram21_run32_eq : (box29424_7_gram21_run0.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b7639043708297329681928154719421)) = box29424_7_gram21_run32 := by decide +kernel

private def box29424_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram21_run32.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421))).map Grid.toRows)
private def box29424_7_gram21_run64 : Option (Grid 12) := box29424_7_gram21_run64Rows.map Grid.ofRows
private theorem box29424_7_gram21_run64_eq : (box29424_7_gram21_run32.bind (run row29424Orientation.signs 32 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421)) = box29424_7_gram21_run64 := by decide +kernel

private def box29424_7_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram21_run64.bind (run row29424Orientation.signs 9 0x61b991b6b1a5a174ba73b763b392b261a470))).map Grid.toRows)
private def box29424_7_gram21_run96 : Option (Grid 12) := box29424_7_gram21_run96Rows.map Grid.ofRows
private theorem box29424_7_gram21_run96_eq : (box29424_7_gram21_run64.bind (run row29424Orientation.signs 9 0x61b991b6b1a5a174ba73b763b392b261a470)) = box29424_7_gram21_run96 := by decide +kernel

private theorem box29424_7_gram21_run : box29424_7_gram19_right.bind (run row29424Orientation.signs 105 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b763904370829732968192815471942163219780a970a470874073407140a098b396a0846174904370829732913296819281962194219780a47087407140a098a0847082913292818740834081408320) = box29424_7_gram21_run96 :=
  run_from_eq row29424Orientation.signs 32 73 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b763904370829732968192815471942163219780a970a470874073407140a098b396a0846174904370829732913296819281962194219780a47087407140a098a0847082913292818740834081408320 box29424_7_gram21_run0_eq (run_from_eq row29424Orientation.signs 32 41 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b7639043708297329681928154719421 box29424_7_gram21_run32_eq (run_from_eq row29424Orientation.signs 32 9 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421 box29424_7_gram21_run64_eq (box29424_7_gram21_run96_eq)))

def box29424_7_gram21 : Tree 12 := .close 105 0x61b991b6b1a5a174ba73b763b392b261a470a398b1a5a084a174a354a054ba63a970a670a4705410a398b397b19650a4a684a084a354a054b7639132a970a4705410b39750a4a084a054b763904386219421632160219780a4705410b39750a4a08461746074b763a0519621a470a370734071405410a398a098b39750a4a084a174b763904370829732968192815471942163219780a970a470874073407140a098b396a0846174904370829732913296819281962194219780a47087407140a098a0847082913292818740834081408320
private theorem box29424_7_gram21_checked : box29424_7_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram21_run (by decide +kernel)

def box29424_7_gram19 : Tree 12 := .split 29 0xa470b76390439421b396973291329681928154719621632181408120a084a6746174708286728472b7628742764291329281b261a47032402140 0 8 (131945207821745) box29424_7_gram20 box29424_7_gram21
private theorem box29424_7_gram19_checked : box29424_7_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram19_run box29424_7_gram19_left_eq box29424_7_gram19_right_eq box29424_7_gram20_checked box29424_7_gram21_checked

def box29424_7_gram17 : Tree 12 := .split 34 0x7140a084a47084707082a4718740a098a186a6846084617421749043a682a0827082867275417621948084703270874073407140a2879083708287408340814081308420 2 4 (-120452862270702) box29424_7_gram18 box29424_7_gram19
private theorem box29424_7_gram17_checked : box29424_7_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram17_run box29424_7_gram17_left_eq box29424_7_gram17_right_eq box29424_7_gram18_checked box29424_7_gram19_checked

private def box29424_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram16_right.bind (run row29424Orientation.signs 11 0x96816174217486727621327073407140708281408130))).map Grid.toRows)
private def box29424_7_gram22_run0 : Option (Grid 12) := box29424_7_gram22_run0Rows.map Grid.ofRows
private theorem box29424_7_gram22_run0_eq : (box29424_7_gram16_right.bind (run row29424Orientation.signs 11 0x96816174217486727621327073407140708281408130)) = box29424_7_gram22_run0 := by decide +kernel

private theorem box29424_7_gram22_run : box29424_7_gram16_right.bind (run row29424Orientation.signs 11 0x96816174217486727621327073407140708281408130) = box29424_7_gram22_run0 :=
  box29424_7_gram22_run0_eq

private def box29424_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram22_run0 0 0 2 4 (-120452862270702) false).map Grid.toRows)
private def box29424_7_gram22_left : Option (Grid 12) := box29424_7_gram22_leftRows.map Grid.ofRows
private theorem box29424_7_gram22_left_eq : splitChild? row29424Orientation.signs box29424_7_gram22_run0 0 0 2 4 (-120452862270702) false = box29424_7_gram22_left := by decide +kernel

private def box29424_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram22_run0 0 0 2 4 (-120452862270702) true).map Grid.toRows)
private def box29424_7_gram22_right : Option (Grid 12) := box29424_7_gram22_rightRows.map Grid.ofRows
private theorem box29424_7_gram22_right_eq : splitChild? row29424Orientation.signs box29424_7_gram22_run0 0 0 2 4 (-120452862270702) true = box29424_7_gram22_right := by decide +kernel

private def box29424_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram22_left.bind (run row29424Orientation.signs 32 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098a087b496b196b16561749043a0727162706291329681658194819281962194218140a28760846174217486728472716287427642604291329281324081408420))).map Grid.toRows)
private def box29424_7_gram23_run0 : Option (Grid 12) := box29424_7_gram23_run0Rows.map Grid.ofRows
private theorem box29424_7_gram23_run0_eq : (box29424_7_gram22_left.bind (run row29424Orientation.signs 32 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098a087b496b196b16561749043a0727162706291329681658194819281962194218140a28760846174217486728472716287427642604291329281324081408420)) = box29424_7_gram23_run0 := by decide +kernel

private def box29424_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram23_run0.bind (run row29424Orientation.signs 16 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098))).map Grid.toRows)
private def box29424_7_gram23_run32 : Option (Grid 12) := box29424_7_gram23_run32Rows.map Grid.ofRows
private theorem box29424_7_gram23_run32_eq : (box29424_7_gram23_run0.bind (run row29424Orientation.signs 16 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098)) = box29424_7_gram23_run32 := by decide +kernel

private theorem box29424_7_gram23_run : box29424_7_gram22_left.bind (run row29424Orientation.signs 48 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098a087b496b196b16561749043a0727162706291329681658194819281962194218140a28760846174217486728472716287427642604291329281324081408420) = box29424_7_gram23_run32 :=
  run_from_eq row29424Orientation.signs 32 16 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098a087b496b196b16561749043a0727162706291329681658194819281962194218140a28760846174217486728472716287427642604291329281324081408420 box29424_7_gram23_run0_eq (box29424_7_gram23_run32_eq)

def box29424_7_gram23 : Tree 12 := .close 48 0x923191b6b1a5ba84a18461749132b89196819281b86196217621a4707140a098a087b496b196b16561749043a0727162706291329681658194819281962194218140a28760846174217486728472716287427642604291329281324081408420
private theorem box29424_7_gram23_checked : box29424_7_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram23_run (by decide +kernel)

private def box29424_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram22_right.bind (run row29424Orientation.signs 32 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674b76291329281a47196219521b396a186a684a674913296819281a471526186216321602183208120617476429132928197615231962187403240814021408420))).map Grid.toRows)
private def box29424_7_gram24_run0 : Option (Grid 12) := box29424_7_gram24_run0Rows.map Grid.ofRows
private theorem box29424_7_gram24_run0_eq : (box29424_7_gram22_right.bind (run row29424Orientation.signs 32 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674b76291329281a47196219521b396a186a684a674913296819281a471526186216321602183208120617476429132928197615231962187403240814021408420)) = box29424_7_gram24_run0 := by decide +kernel

private def box29424_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram24_run0.bind (run row29424Orientation.signs 32 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674))).map Grid.toRows)
private def box29424_7_gram24_run32 : Option (Grid 12) := box29424_7_gram24_run32Rows.map Grid.ofRows
private theorem box29424_7_gram24_run32_eq : (box29424_7_gram24_run0.bind (run row29424Orientation.signs 32 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674)) = box29424_7_gram24_run32 := by decide +kernel

private def box29424_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram24_run32.bind (run row29424Orientation.signs 32 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392))).map Grid.toRows)
private def box29424_7_gram24_run64 : Option (Grid 12) := box29424_7_gram24_run64Rows.map Grid.ofRows
private theorem box29424_7_gram24_run64_eq : (box29424_7_gram24_run32.bind (run row29424Orientation.signs 32 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392)) = box29424_7_gram24_run64 := by decide +kernel

private def box29424_7_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram24_run64.bind (run row29424Orientation.signs 16 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186))).map Grid.toRows)
private def box29424_7_gram24_run96 : Option (Grid 12) := box29424_7_gram24_run96Rows.map Grid.ofRows
private theorem box29424_7_gram24_run96_eq : (box29424_7_gram24_run64.bind (run row29424Orientation.signs 16 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186)) = box29424_7_gram24_run96 := by decide +kernel

private theorem box29424_7_gram24_run : box29424_7_gram22_right.bind (run row29424Orientation.signs 112 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674b76291329281a47196219521b396a186a684a674913296819281a471526186216321602183208120617476429132928197615231962187403240814021408420) = box29424_7_gram24_run96 :=
  run_from_eq row29424Orientation.signs 32 80 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674b76291329281a47196219521b396a186a684a674913296819281a471526186216321602183208120617476429132928197615231962187403240814021408420 box29424_7_gram24_run0_eq (run_from_eq row29424Orientation.signs 32 48 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674 box29424_7_gram24_run32_eq (run_from_eq row29424Orientation.signs 32 16 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392 box29424_7_gram24_run64_eq (box29424_7_gram24_run96_eq)))

private def box29424_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram24_run96 0 0 0 8 (153316111413811) false).map Grid.toRows)
private def box29424_7_gram24_left : Option (Grid 12) := box29424_7_gram24_leftRows.map Grid.ofRows
private theorem box29424_7_gram24_left_eq : splitChild? row29424Orientation.signs box29424_7_gram24_run96 0 0 0 8 (153316111413811) false = box29424_7_gram24_left := by decide +kernel

private def box29424_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram24_run96 0 0 0 8 (153316111413811) true).map Grid.toRows)
private def box29424_7_gram24_right : Option (Grid 12) := box29424_7_gram24_rightRows.map Grid.ofRows
private theorem box29424_7_gram24_right_eq : splitChild? row29424Orientation.signs box29424_7_gram24_run96 0 0 0 8 (153316111413811) true = box29424_7_gram24_right := by decide +kernel

private def box29424_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram24_left.bind (run row29424Orientation.signs 19 0x75a885a687a585a4a68465b3b3929281547185617561a6518621a670a4708740814084208120))).map Grid.toRows)
private def box29424_7_gram25_run0 : Option (Grid 12) := box29424_7_gram25_run0Rows.map Grid.ofRows
private theorem box29424_7_gram25_run0_eq : (box29424_7_gram24_left.bind (run row29424Orientation.signs 19 0x75a885a687a585a4a68465b3b3929281547185617561a6518621a670a4708740814084208120)) = box29424_7_gram25_run0 := by decide +kernel

private theorem box29424_7_gram25_run : box29424_7_gram24_left.bind (run row29424Orientation.signs 19 0x75a885a687a585a4a68465b3b3929281547185617561a6518621a670a4708740814084208120) = box29424_7_gram25_run0 :=
  box29424_7_gram25_run0_eq

def box29424_7_gram25 : Tree 12 := .close 19 0x75a885a687a585a4a68465b3b3929281547185617561a6518621a670a4708740814084208120
private theorem box29424_7_gram25_checked : box29424_7_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram25_run (by decide +kernel)

private def box29424_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram24_right.bind (run row29424Orientation.signs 21 0xa651a670a186a086a1b5a684a05465b3ba735073b753b392b19292815471a6518621a670a47081408420))).map Grid.toRows)
private def box29424_7_gram26_run0 : Option (Grid 12) := box29424_7_gram26_run0Rows.map Grid.ofRows
private theorem box29424_7_gram26_run0_eq : (box29424_7_gram24_right.bind (run row29424Orientation.signs 21 0xa651a670a186a086a1b5a684a05465b3ba735073b753b392b19292815471a6518621a670a47081408420)) = box29424_7_gram26_run0 := by decide +kernel

private theorem box29424_7_gram26_run : box29424_7_gram24_right.bind (run row29424Orientation.signs 21 0xa651a670a186a086a1b5a684a05465b3ba735073b753b392b19292815471a6518621a670a47081408420) = box29424_7_gram26_run0 :=
  box29424_7_gram26_run0_eq

def box29424_7_gram26 : Tree 12 := .close 21 0xa651a670a186a086a1b5a684a05465b3ba735073b753b392b19292815471a6518621a670a47081408420
private theorem box29424_7_gram26_checked : box29424_7_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram26_run (by decide +kernel)

def box29424_7_gram24 : Tree 12 := .split 112 0x75a8a39885a7a186a054a082a6725471a651a2515021a970a47075a885a7a186a67465b3b392a082a47185617561b2615261a651a251a186b16565b35073b392b192b2615261a651b16575b365b3b763b392b1927532b2615261b16565b3b392b192b26165b9a098b1659043b19297329281b2619521942165b9b196b16552619621952165b9913292815261952165b9a674a47152619621952165b9a186a674b76291329281a47196219521b396a186a684a674913296819281a471526186216321602183208120617476429132928197615231962187403240814021408420 0 8 (153316111413811) box29424_7_gram25 box29424_7_gram26
private theorem box29424_7_gram24_checked : box29424_7_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram24_run box29424_7_gram24_left_eq box29424_7_gram24_right_eq box29424_7_gram25_checked box29424_7_gram26_checked

def box29424_7_gram22 : Tree 12 := .split 11 0x96816174217486727621327073407140708281408130 2 4 (-120452862270702) box29424_7_gram23 box29424_7_gram24
private theorem box29424_7_gram22_checked : box29424_7_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram22_run box29424_7_gram22_left_eq box29424_7_gram22_right_eq box29424_7_gram23_checked box29424_7_gram24_checked

def box29424_7_gram16 : Tree 12 := .split 9 0x973173407082847287408472876484727642 0 8 (142630659617778) box29424_7_gram17 box29424_7_gram22
private theorem box29424_7_gram16_checked : box29424_7_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram16_run box29424_7_gram16_left_eq box29424_7_gram16_right_eq box29424_7_gram17_checked box29424_7_gram22_checked

def box29424_7_gram14 : Tree 12 := .split 1 0x8420 2 4 (-138689645219684) box29424_7_gram15 box29424_7_gram16
theorem box29424_7_gram14_checked : box29424_7_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram14_run box29424_7_gram14_left_eq box29424_7_gram14_right_eq box29424_7_gram15_checked box29424_7_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
