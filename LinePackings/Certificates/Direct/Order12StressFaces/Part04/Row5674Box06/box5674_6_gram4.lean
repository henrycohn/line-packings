module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram3_left.bind (run row5674Orientation.signs 1 0x98a7))).map Grid.toRows)
private def box5674_6_gram4_run0 : Option (Grid 12) := box5674_6_gram4_run0Rows.map Grid.ofRows
private theorem box5674_6_gram4_run0_eq : (box5674_6_gram3_left.bind (run row5674Orientation.signs 1 0x98a7)) = box5674_6_gram4_run0 := by decide +kernel

private theorem box5674_6_gram4_run : box5674_6_gram3_left.bind (run row5674Orientation.signs 1 0x98a7) = box5674_6_gram4_run0 :=
  box5674_6_gram4_run0_eq

private def box5674_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram4_run0 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5674_6_gram4_left : Option (Grid 12) := box5674_6_gram4_leftRows.map Grid.ofRows
private theorem box5674_6_gram4_left_eq : splitChild? row5674Orientation.signs box5674_6_gram4_run0 0 0 1 9 (63219753662580) false = box5674_6_gram4_left := by decide +kernel

private def box5674_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram4_run0 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5674_6_gram4_right : Option (Grid 12) := box5674_6_gram4_rightRows.map Grid.ofRows
private theorem box5674_6_gram4_right_eq : splitChild? row5674Orientation.signs box5674_6_gram4_run0 0 0 1 9 (63219753662580) true = box5674_6_gram4_right := by decide +kernel

private def box5674_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram4_left.bind (run row5674Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5674_6_gram5_run0 : Option (Grid 12) := box5674_6_gram5_run0Rows.map Grid.ofRows
private theorem box5674_6_gram5_run0_eq : (box5674_6_gram4_left.bind (run row5674Orientation.signs 3 0x403181944391)) = box5674_6_gram5_run0 := by decide +kernel

private theorem box5674_6_gram5_run : box5674_6_gram4_left.bind (run row5674Orientation.signs 3 0x403181944391) = box5674_6_gram5_run0 :=
  box5674_6_gram5_run0_eq

private def box5674_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram5_run0 0 0 3 9 (-167058242280947) false).map Grid.toRows)
private def box5674_6_gram5_left : Option (Grid 12) := box5674_6_gram5_leftRows.map Grid.ofRows
private theorem box5674_6_gram5_left_eq : splitChild? row5674Orientation.signs box5674_6_gram5_run0 0 0 3 9 (-167058242280947) false = box5674_6_gram5_left := by decide +kernel

private def box5674_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram5_run0 0 0 3 9 (-167058242280947) true).map Grid.toRows)
private def box5674_6_gram5_right : Option (Grid 12) := box5674_6_gram5_rightRows.map Grid.ofRows
private theorem box5674_6_gram5_right_eq : splitChild? row5674Orientation.signs box5674_6_gram5_run0 0 0 3 9 (-167058242280947) true = box5674_6_gram5_right := by decide +kernel

private def box5674_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram5_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_6_gram6_run0 : Option (Grid 12) := box5674_6_gram6_run0Rows.map Grid.ofRows
private theorem box5674_6_gram6_run0_eq : (box5674_6_gram5_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_6_gram6_run0 := by decide +kernel

private theorem box5674_6_gram6_run : box5674_6_gram5_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_6_gram6_run0 :=
  box5674_6_gram6_run0_eq

def box5674_6_gram6 : Tree 12 := .close 1 0x7394
private theorem box5674_6_gram6_checked : box5674_6_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram6_run (by decide +kernel)

private def box5674_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram5_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_6_gram7_run0 : Option (Grid 12) := box5674_6_gram7_run0Rows.map Grid.ofRows
private theorem box5674_6_gram7_run0_eq : (box5674_6_gram5_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_6_gram7_run0 := by decide +kernel

private theorem box5674_6_gram7_run : box5674_6_gram5_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_6_gram7_run0 :=
  box5674_6_gram7_run0_eq

private def box5674_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram7_run0 0 0 7 9 (-183085206186910) false).map Grid.toRows)
private def box5674_6_gram7_left : Option (Grid 12) := box5674_6_gram7_leftRows.map Grid.ofRows
private theorem box5674_6_gram7_left_eq : splitChild? row5674Orientation.signs box5674_6_gram7_run0 0 0 7 9 (-183085206186910) false = box5674_6_gram7_left := by decide +kernel

private def box5674_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram7_run0 0 0 7 9 (-183085206186910) true).map Grid.toRows)
private def box5674_6_gram7_right : Option (Grid 12) := box5674_6_gram7_rightRows.map Grid.ofRows
private theorem box5674_6_gram7_right_eq : splitChild? row5674Orientation.signs box5674_6_gram7_run0 0 0 7 9 (-183085206186910) true = box5674_6_gram7_right := by decide +kernel

private def box5674_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_6_gram8_run0 : Option (Grid 12) := box5674_6_gram8_run0Rows.map Grid.ofRows
private theorem box5674_6_gram8_run0_eq : (box5674_6_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_6_gram8_run0 := by decide +kernel

private theorem box5674_6_gram8_run : box5674_6_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_6_gram8_run0 :=
  box5674_6_gram8_run0_eq

def box5674_6_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_6_gram8_checked : box5674_6_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram8_run (by decide +kernel)

private def box5674_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram7_right.bind (run row5674Orientation.signs 8 0xb396a29572a995b8b932b2a3ba93b498b396a29595b8b932b263a3978297b3967293b932))).map Grid.toRows)
private def box5674_6_gram9_run0 : Option (Grid 12) := box5674_6_gram9_run0Rows.map Grid.ofRows
private theorem box5674_6_gram9_run0_eq : (box5674_6_gram7_right.bind (run row5674Orientation.signs 8 0xb396a29572a995b8b932b2a3ba93b498b396a29595b8b932b263a3978297b3967293b932)) = box5674_6_gram9_run0 := by decide +kernel

private def box5674_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram9_run0.bind (run row5674Orientation.signs 8 0xb396a29572a995b8b932b2a3ba93b498b396a295))).map Grid.toRows)
private def box5674_6_gram9_run8 : Option (Grid 12) := box5674_6_gram9_run8Rows.map Grid.ofRows
private theorem box5674_6_gram9_run8_eq : (box5674_6_gram9_run0.bind (run row5674Orientation.signs 8 0xb396a29572a995b8b932b2a3ba93b498b396a295)) = box5674_6_gram9_run8 := by decide +kernel

private def box5674_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram9_run8.bind (run row5674Orientation.signs 2 0xb396a295))).map Grid.toRows)
private def box5674_6_gram9_run16 : Option (Grid 12) := box5674_6_gram9_run16Rows.map Grid.ofRows
private theorem box5674_6_gram9_run16_eq : (box5674_6_gram9_run8.bind (run row5674Orientation.signs 2 0xb396a295)) = box5674_6_gram9_run16 := by decide +kernel

private theorem box5674_6_gram9_run : box5674_6_gram7_right.bind (run row5674Orientation.signs 18 0xb396a29572a995b8b932b2a3ba93b498b396a29595b8b932b263a3978297b3967293b932) = box5674_6_gram9_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb396a29572a995b8b932b2a3ba93b498b396a29595b8b932b263a3978297b3967293b932 box5674_6_gram9_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb396a29572a995b8b932b2a3ba93b498b396a295 box5674_6_gram9_run8_eq (box5674_6_gram9_run16_eq))

private def box5674_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram9_run16 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5674_6_gram9_left : Option (Grid 12) := box5674_6_gram9_leftRows.map Grid.ofRows
private theorem box5674_6_gram9_left_eq : splitChild? row5674Orientation.signs box5674_6_gram9_run16 0 0 1 9 (41641930874279) false = box5674_6_gram9_left := by decide +kernel

private def box5674_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram9_run16 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5674_6_gram9_right : Option (Grid 12) := box5674_6_gram9_rightRows.map Grid.ofRows
private theorem box5674_6_gram9_right_eq : splitChild? row5674Orientation.signs box5674_6_gram9_run16 0 0 1 9 (41641930874279) true = box5674_6_gram9_right := by decide +kernel

private def box5674_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram9_left.bind (run row5674Orientation.signs 8 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9429781947492b1624391429140919261))).map Grid.toRows)
private def box5674_6_gram10_run0 : Option (Grid 12) := box5674_6_gram10_run0Rows.map Grid.ofRows
private theorem box5674_6_gram10_run0_eq : (box5674_6_gram9_left.bind (run row5674Orientation.signs 8 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9429781947492b1624391429140919261)) = box5674_6_gram10_run0 := by decide +kernel

private def box5674_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram10_run0.bind (run row5674Orientation.signs 8 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9))).map Grid.toRows)
private def box5674_6_gram10_run8 : Option (Grid 12) := box5674_6_gram10_run8Rows.map Grid.ofRows
private theorem box5674_6_gram10_run8_eq : (box5674_6_gram10_run0.bind (run row5674Orientation.signs 8 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9)) = box5674_6_gram10_run8 := by decide +kernel

private def box5674_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram10_run8.bind (run row5674Orientation.signs 8 0x98b292b1b2918291b9619261b92198702130329782b6b184))).map Grid.toRows)
private def box5674_6_gram10_run16 : Option (Grid 12) := box5674_6_gram10_run16Rows.map Grid.ofRows
private theorem box5674_6_gram10_run16_eq : (box5674_6_gram10_run8.bind (run row5674Orientation.signs 8 0x98b292b1b2918291b9619261b92198702130329782b6b184)) = box5674_6_gram10_run16 := by decide +kernel

private def box5674_6_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram10_run16.bind (run row5674Orientation.signs 4 0x98b292b1b2918291))).map Grid.toRows)
private def box5674_6_gram10_run24 : Option (Grid 12) := box5674_6_gram10_run24Rows.map Grid.ofRows
private theorem box5674_6_gram10_run24_eq : (box5674_6_gram10_run16.bind (run row5674Orientation.signs 4 0x98b292b1b2918291)) = box5674_6_gram10_run24 := by decide +kernel

private theorem box5674_6_gram10_run : box5674_6_gram9_left.bind (run row5674Orientation.signs 28 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9429781947492b1624391429140919261) = box5674_6_gram10_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9429781947492b1624391429140919261 box5674_6_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9 box5674_6_gram10_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x98b292b1b2918291b9619261b92198702130329782b6b184 box5674_6_gram10_run16_eq (box5674_6_gram10_run24_eq)))

def box5674_6_gram10 : Tree 12 := .close 28 0x98b292b1b2918291b9619261b92198702130329782b6b1848092b4328691829180918041427072a9429781947492b1624391429140919261
private theorem box5674_6_gram10_checked : box5674_6_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram10_run (by decide +kernel)

private def box5674_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram9_right.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba91a291a132a291b184a1b3a193b162))).map Grid.toRows)
private def box5674_6_gram11_run0 : Option (Grid 12) := box5674_6_gram11_run0Rows.map Grid.ofRows
private theorem box5674_6_gram11_run0_eq : (box5674_6_gram9_right.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba91a291a132a291b184a1b3a193b162)) = box5674_6_gram11_run0 := by decide +kernel

private def box5674_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram11_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram11_run8 : Option (Grid 12) := box5674_6_gram11_run8Rows.map Grid.ofRows
private theorem box5674_6_gram11_run8_eq : (box5674_6_gram11_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3)) = box5674_6_gram11_run8 := by decide +kernel

private def box5674_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram11_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396))).map Grid.toRows)
private def box5674_6_gram11_run16 : Option (Grid 12) := box5674_6_gram11_run16Rows.map Grid.ofRows
private theorem box5674_6_gram11_run16_eq : (box5674_6_gram11_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396)) = box5674_6_gram11_run16 := by decide +kernel

private def box5674_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram11_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram11_run24 : Option (Grid 12) := box5674_6_gram11_run24Rows.map Grid.ofRows
private theorem box5674_6_gram11_run24_eq : (box5674_6_gram11_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a3)) = box5674_6_gram11_run24 := by decide +kernel

private def box5674_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram11_run24.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a3))).map Grid.toRows)
private def box5674_6_gram11_run32 : Option (Grid 12) := box5674_6_gram11_run32Rows.map Grid.ofRows
private theorem box5674_6_gram11_run32_eq : (box5674_6_gram11_run24.bind (run row5674Orientation.signs 8 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a3)) = box5674_6_gram11_run32 := by decide +kernel

private def box5674_6_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram11_run32.bind (run row5674Orientation.signs 2 0x92a5a2b3))).map Grid.toRows)
private def box5674_6_gram11_run40 : Option (Grid 12) := box5674_6_gram11_run40Rows.map Grid.ofRows
private theorem box5674_6_gram11_run40_eq : (box5674_6_gram11_run32.bind (run row5674Orientation.signs 2 0x92a5a2b3)) = box5674_6_gram11_run40 := by decide +kernel

private theorem box5674_6_gram11_run : box5674_6_gram9_right.bind (run row5674Orientation.signs 42 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba91a291a132a291b184a1b3a193b162) = box5674_6_gram11_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba91a291a132a291b184a1b3a193b162 box5674_6_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3 box5674_6_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396 box5674_6_gram11_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a3 box5674_6_gram11_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a3 box5674_6_gram11_run32_eq (box5674_6_gram11_run40_eq)))))

def box5674_6_gram11 : Tree 12 := .close 42 0x92a5a2b3ba32952132ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba91a291a132a291b184a1b3a193b162
private theorem box5674_6_gram11_checked : box5674_6_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram11_run (by decide +kernel)

def box5674_6_gram9 : Tree 12 := .split 18 0xb396a29572a995b8b932b2a3ba93b498b396a29595b8b932b263a3978297b3967293b932 1 9 (41641930874279) box5674_6_gram10 box5674_6_gram11
private theorem box5674_6_gram9_checked : box5674_6_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram9_run box5674_6_gram9_left_eq box5674_6_gram9_right_eq box5674_6_gram10_checked box5674_6_gram11_checked

def box5674_6_gram7 : Tree 12 := .split 1 0x9063 7 9 (-183085206186910) box5674_6_gram8 box5674_6_gram9
private theorem box5674_6_gram7_checked : box5674_6_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram7_run box5674_6_gram7_left_eq box5674_6_gram7_right_eq box5674_6_gram8_checked box5674_6_gram9_checked

def box5674_6_gram5 : Tree 12 := .split 3 0x403181944391 3 9 (-167058242280947) box5674_6_gram6 box5674_6_gram7
private theorem box5674_6_gram5_checked : box5674_6_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram5_run box5674_6_gram5_left_eq box5674_6_gram5_right_eq box5674_6_gram6_checked box5674_6_gram7_checked

private theorem box5674_6_gram12_run : box5674_6_gram4_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram4_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram4_right

private def box5674_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram4_right 0 0 3 9 (-157686829824198) false).map Grid.toRows)
private def box5674_6_gram12_left : Option (Grid 12) := box5674_6_gram12_leftRows.map Grid.ofRows
private theorem box5674_6_gram12_left_eq : splitChild? row5674Orientation.signs box5674_6_gram4_right 0 0 3 9 (-157686829824198) false = box5674_6_gram12_left := by decide +kernel

private def box5674_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram4_right 0 0 3 9 (-157686829824198) true).map Grid.toRows)
private def box5674_6_gram12_right : Option (Grid 12) := box5674_6_gram12_rightRows.map Grid.ofRows
private theorem box5674_6_gram12_right_eq : splitChild? row5674Orientation.signs box5674_6_gram4_right 0 0 3 9 (-157686829824198) true = box5674_6_gram12_right := by decide +kernel

private def box5674_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram12_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram13_run0 : Option (Grid 12) := box5674_6_gram13_run0Rows.map Grid.ofRows
private theorem box5674_6_gram13_run0_eq : (box5674_6_gram12_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram13_run0 := by decide +kernel

private theorem box5674_6_gram13_run : box5674_6_gram12_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram13_run0 :=
  box5674_6_gram13_run0_eq

def box5674_6_gram13 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram13_checked : box5674_6_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram13_run (by decide +kernel)

private def box5674_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram12_right.bind (run row5674Orientation.signs 8 0xb396b2a3ba93b932a295b2a3ba9395b8b396a293b932a397b293))).map Grid.toRows)
private def box5674_6_gram14_run0 : Option (Grid 12) := box5674_6_gram14_run0Rows.map Grid.ofRows
private theorem box5674_6_gram14_run0_eq : (box5674_6_gram12_right.bind (run row5674Orientation.signs 8 0xb396b2a3ba93b932a295b2a3ba9395b8b396a293b932a397b293)) = box5674_6_gram14_run0 := by decide +kernel

private def box5674_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram14_run0.bind (run row5674Orientation.signs 5 0xb396b2a3ba93b932a295))).map Grid.toRows)
private def box5674_6_gram14_run8 : Option (Grid 12) := box5674_6_gram14_run8Rows.map Grid.ofRows
private theorem box5674_6_gram14_run8_eq : (box5674_6_gram14_run0.bind (run row5674Orientation.signs 5 0xb396b2a3ba93b932a295)) = box5674_6_gram14_run8 := by decide +kernel

private theorem box5674_6_gram14_run : box5674_6_gram12_right.bind (run row5674Orientation.signs 13 0xb396b2a3ba93b932a295b2a3ba9395b8b396a293b932a397b293) = box5674_6_gram14_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xb396b2a3ba93b932a295b2a3ba9395b8b396a293b932a397b293 box5674_6_gram14_run0_eq (box5674_6_gram14_run8_eq)

private def box5674_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram14_run8 0 0 7 9 (-183085206186910) false).map Grid.toRows)
private def box5674_6_gram14_left : Option (Grid 12) := box5674_6_gram14_leftRows.map Grid.ofRows
private theorem box5674_6_gram14_left_eq : splitChild? row5674Orientation.signs box5674_6_gram14_run8 0 0 7 9 (-183085206186910) false = box5674_6_gram14_left := by decide +kernel

private def box5674_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram14_run8 0 0 7 9 (-183085206186910) true).map Grid.toRows)
private def box5674_6_gram14_right : Option (Grid 12) := box5674_6_gram14_rightRows.map Grid.ofRows
private theorem box5674_6_gram14_right_eq : splitChild? row5674Orientation.signs box5674_6_gram14_run8 0 0 7 9 (-183085206186910) true = box5674_6_gram14_right := by decide +kernel

private def box5674_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram14_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_6_gram15_run0 : Option (Grid 12) := box5674_6_gram15_run0Rows.map Grid.ofRows
private theorem box5674_6_gram15_run0_eq : (box5674_6_gram14_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_6_gram15_run0 := by decide +kernel

private theorem box5674_6_gram15_run : box5674_6_gram14_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_6_gram15_run0 :=
  box5674_6_gram15_run0_eq

def box5674_6_gram15 : Tree 12 := .close 1 0x9074
private theorem box5674_6_gram15_checked : box5674_6_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram15_run (by decide +kernel)

private def box5674_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram14_right.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52a2b3b2a3ba93a397a2b3b2a3ba93b932))).map Grid.toRows)
private def box5674_6_gram16_run0 : Option (Grid 12) := box5674_6_gram16_run0Rows.map Grid.ofRows
private theorem box5674_6_gram16_run0_eq : (box5674_6_gram14_right.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52a2b3b2a3ba93a397a2b3b2a3ba93b932)) = box5674_6_gram16_run0 := by decide +kernel

private def box5674_6_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram16_run0.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52))).map Grid.toRows)
private def box5674_6_gram16_run8 : Option (Grid 12) := box5674_6_gram16_run8Rows.map Grid.ofRows
private theorem box5674_6_gram16_run8_eq : (box5674_6_gram16_run0.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52)) = box5674_6_gram16_run8 := by decide +kernel

private def box5674_6_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram16_run8.bind (run row5674Orientation.signs 5 0x32a992a5a295a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram16_run16 : Option (Grid 12) := box5674_6_gram16_run16Rows.map Grid.ofRows
private theorem box5674_6_gram16_run16_eq : (box5674_6_gram16_run8.bind (run row5674Orientation.signs 5 0x32a992a5a295a2b3b2a3)) = box5674_6_gram16_run16 := by decide +kernel

private theorem box5674_6_gram16_run : box5674_6_gram14_right.bind (run row5674Orientation.signs 21 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52a2b3b2a3ba93a397a2b3b2a3ba93b932) = box5674_6_gram16_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52a2b3b2a3ba93a397a2b3b2a3ba93b932 box5674_6_gram16_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52 box5674_6_gram16_run8_eq (box5674_6_gram16_run16_eq))

def box5674_6_gram16 : Tree 12 := .close 21 0x32a992a5a295a2b3b2a3a3b295a2b3a2ba32a2b3b2a3b3a2ba52a2b3b2a3ba93a397a2b3b2a3ba93b932
private theorem box5674_6_gram16_checked : box5674_6_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram16_run (by decide +kernel)

def box5674_6_gram14 : Tree 12 := .split 13 0xb396b2a3ba93b932a295b2a3ba9395b8b396a293b932a397b293 7 9 (-183085206186910) box5674_6_gram15 box5674_6_gram16
private theorem box5674_6_gram14_checked : box5674_6_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram14_run box5674_6_gram14_left_eq box5674_6_gram14_right_eq box5674_6_gram15_checked box5674_6_gram16_checked

def box5674_6_gram12 : Tree 12 := .split 0 0x0 3 9 (-157686829824198) box5674_6_gram13 box5674_6_gram14
private theorem box5674_6_gram12_checked : box5674_6_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram12_run box5674_6_gram12_left_eq box5674_6_gram12_right_eq box5674_6_gram13_checked box5674_6_gram14_checked

def box5674_6_gram4 : Tree 12 := .split 1 0x98a7 1 9 (63219753662580) box5674_6_gram5 box5674_6_gram12
theorem box5674_6_gram4_checked : box5674_6_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram4_run box5674_6_gram4_left_eq box5674_6_gram4_right_eq box5674_6_gram5_checked box5674_6_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
