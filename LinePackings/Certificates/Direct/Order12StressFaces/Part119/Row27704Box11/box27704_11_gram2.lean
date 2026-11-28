module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds

/-! # Gram checks for row 27704 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_11_gram2_run : box27704_11_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_11_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_11_gram1_left

private def box27704_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram1_left 0 0 0 8 (74273345197498) false).map Grid.toRows)
private def box27704_11_gram2_left : Option (Grid 12) := box27704_11_gram2_leftRows.map Grid.ofRows
private theorem box27704_11_gram2_left_eq : splitChild? row27704Orientation.signs box27704_11_gram1_left 0 0 0 8 (74273345197498) false = box27704_11_gram2_left := by decide +kernel

private def box27704_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram1_left 0 0 0 8 (74273345197498) true).map Grid.toRows)
private def box27704_11_gram2_right : Option (Grid 12) := box27704_11_gram2_rightRows.map Grid.ofRows
private theorem box27704_11_gram2_right_eq : splitChild? row27704Orientation.signs box27704_11_gram1_left 0 0 0 8 (74273345197498) true = box27704_11_gram2_right := by decide +kernel

private def box27704_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram2_left.bind (run row27704Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27704_11_gram3_run0 : Option (Grid 12) := box27704_11_gram3_run0Rows.map Grid.ofRows
private theorem box27704_11_gram3_run0_eq : (box27704_11_gram2_left.bind (run row27704Orientation.signs 1 0xb083)) = box27704_11_gram3_run0 := by decide +kernel

private theorem box27704_11_gram3_run : box27704_11_gram2_left.bind (run row27704Orientation.signs 1 0xb083) = box27704_11_gram3_run0 :=
  box27704_11_gram3_run0_eq

private def box27704_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram3_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box27704_11_gram3_left : Option (Grid 12) := box27704_11_gram3_leftRows.map Grid.ofRows
private theorem box27704_11_gram3_left_eq : splitChild? row27704Orientation.signs box27704_11_gram3_run0 0 0 2 3 (57732647838023) false = box27704_11_gram3_left := by decide +kernel

private def box27704_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram3_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box27704_11_gram3_right : Option (Grid 12) := box27704_11_gram3_rightRows.map Grid.ofRows
private theorem box27704_11_gram3_right_eq : splitChild? row27704Orientation.signs box27704_11_gram3_run0 0 0 2 3 (57732647838023) true = box27704_11_gram3_right := by decide +kernel

private def box27704_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram3_left.bind (run row27704Orientation.signs 5 0xb132a28782b6b2638230))).map Grid.toRows)
private def box27704_11_gram4_run0 : Option (Grid 12) := box27704_11_gram4_run0Rows.map Grid.ofRows
private theorem box27704_11_gram4_run0_eq : (box27704_11_gram3_left.bind (run row27704Orientation.signs 5 0xb132a28782b6b2638230)) = box27704_11_gram4_run0 := by decide +kernel

private theorem box27704_11_gram4_run : box27704_11_gram3_left.bind (run row27704Orientation.signs 5 0xb132a28782b6b2638230) = box27704_11_gram4_run0 :=
  box27704_11_gram4_run0_eq

private def box27704_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram4_run0 0 0 0 8 (51948717060130) false).map Grid.toRows)
private def box27704_11_gram4_left : Option (Grid 12) := box27704_11_gram4_leftRows.map Grid.ofRows
private theorem box27704_11_gram4_left_eq : splitChild? row27704Orientation.signs box27704_11_gram4_run0 0 0 0 8 (51948717060130) false = box27704_11_gram4_left := by decide +kernel

private def box27704_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram4_run0 0 0 0 8 (51948717060130) true).map Grid.toRows)
private def box27704_11_gram4_right : Option (Grid 12) := box27704_11_gram4_rightRows.map Grid.ofRows
private theorem box27704_11_gram4_right_eq : splitChild? row27704Orientation.signs box27704_11_gram4_run0 0 0 0 8 (51948717060130) true = box27704_11_gram4_right := by decide +kernel

private def box27704_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram4_left.bind (run row27704Orientation.signs 22 0x543143808620a1b56094619360b2ba32b481408184909180b098a287908361b2a382b1324081872121808230))).map Grid.toRows)
private def box27704_11_gram5_run0 : Option (Grid 12) := box27704_11_gram5_run0Rows.map Grid.ofRows
private theorem box27704_11_gram5_run0_eq : (box27704_11_gram4_left.bind (run row27704Orientation.signs 22 0x543143808620a1b56094619360b2ba32b481408184909180b098a287908361b2a382b1324081872121808230)) = box27704_11_gram5_run0 := by decide +kernel

private theorem box27704_11_gram5_run : box27704_11_gram4_left.bind (run row27704Orientation.signs 22 0x543143808620a1b56094619360b2ba32b481408184909180b098a287908361b2a382b1324081872121808230) = box27704_11_gram5_run0 :=
  box27704_11_gram5_run0_eq

private def box27704_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram5_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box27704_11_gram5_left : Option (Grid 12) := box27704_11_gram5_leftRows.map Grid.ofRows
private theorem box27704_11_gram5_left_eq : splitChild? row27704Orientation.signs box27704_11_gram5_run0 0 0 2 3 (41614309121560) false = box27704_11_gram5_left := by decide +kernel

private def box27704_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram5_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box27704_11_gram5_right : Option (Grid 12) := box27704_11_gram5_rightRows.map Grid.ofRows
private theorem box27704_11_gram5_right_eq : splitChild? row27704Orientation.signs box27704_11_gram5_run0 0 0 2 3 (41614309121560) true = box27704_11_gram5_right := by decide +kernel

private def box27704_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram5_left.bind (run row27704Orientation.signs 22 0xb4a554b3b482a47254a1a481b451ba2142802180a2b88296a1b5b1a59283ba32b132a2818621a32182302130))).map Grid.toRows)
private def box27704_11_gram6_run0 : Option (Grid 12) := box27704_11_gram6_run0Rows.map Grid.ofRows
private theorem box27704_11_gram6_run0_eq : (box27704_11_gram5_left.bind (run row27704Orientation.signs 22 0xb4a554b3b482a47254a1a481b451ba2142802180a2b88296a1b5b1a59283ba32b132a2818621a32182302130)) = box27704_11_gram6_run0 := by decide +kernel

private theorem box27704_11_gram6_run : box27704_11_gram5_left.bind (run row27704Orientation.signs 22 0xb4a554b3b482a47254a1a481b451ba2142802180a2b88296a1b5b1a59283ba32b132a2818621a32182302130) = box27704_11_gram6_run0 :=
  box27704_11_gram6_run0_eq

def box27704_11_gram6 : Tree 12 := .close 22 0xb4a554b3b482a47254a1a481b451ba2142802180a2b88296a1b5b1a59283ba32b132a2818621a32182302130
private theorem box27704_11_gram6_checked : box27704_11_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram6_run (by decide +kernel)

private def box27704_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram5_right.bind (run row27704Orientation.signs 14 0x42a7a4814280a2b88296a1b581939162b13261329231ba2186212130))).map Grid.toRows)
private def box27704_11_gram7_run0 : Option (Grid 12) := box27704_11_gram7_run0Rows.map Grid.ofRows
private theorem box27704_11_gram7_run0_eq : (box27704_11_gram5_right.bind (run row27704Orientation.signs 14 0x42a7a4814280a2b88296a1b581939162b13261329231ba2186212130)) = box27704_11_gram7_run0 := by decide +kernel

private theorem box27704_11_gram7_run : box27704_11_gram5_right.bind (run row27704Orientation.signs 14 0x42a7a4814280a2b88296a1b581939162b13261329231ba2186212130) = box27704_11_gram7_run0 :=
  box27704_11_gram7_run0_eq

def box27704_11_gram7 : Tree 12 := .close 14 0x42a7a4814280a2b88296a1b581939162b13261329231ba2186212130
private theorem box27704_11_gram7_checked : box27704_11_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram7_run (by decide +kernel)

def box27704_11_gram5 : Tree 12 := .split 22 0x543143808620a1b56094619360b2ba32b481408184909180b098a287908361b2a382b1324081872121808230 2 3 (41614309121560) box27704_11_gram6 box27704_11_gram7
private theorem box27704_11_gram5_checked : box27704_11_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram5_run box27704_11_gram5_left_eq box27704_11_gram5_right_eq box27704_11_gram6_checked box27704_11_gram7_checked

private def box27704_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram4_right.bind (run row27704Orientation.signs 10 0x4380b481849040818490b0989083a08140818130))).map Grid.toRows)
private def box27704_11_gram8_run0 : Option (Grid 12) := box27704_11_gram8_run0Rows.map Grid.ofRows
private theorem box27704_11_gram8_run0_eq : (box27704_11_gram4_right.bind (run row27704Orientation.signs 10 0x4380b481849040818490b0989083a08140818130)) = box27704_11_gram8_run0 := by decide +kernel

private theorem box27704_11_gram8_run : box27704_11_gram4_right.bind (run row27704Orientation.signs 10 0x4380b481849040818490b0989083a08140818130) = box27704_11_gram8_run0 :=
  box27704_11_gram8_run0_eq

private def box27704_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram8_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box27704_11_gram8_left : Option (Grid 12) := box27704_11_gram8_leftRows.map Grid.ofRows
private theorem box27704_11_gram8_left_eq : splitChild? row27704Orientation.signs box27704_11_gram8_run0 0 0 2 3 (41614309121560) false = box27704_11_gram8_left := by decide +kernel

private def box27704_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram8_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box27704_11_gram8_right : Option (Grid 12) := box27704_11_gram8_rightRows.map Grid.ofRows
private theorem box27704_11_gram8_right_eq : splitChild? row27704Orientation.signs box27704_11_gram8_run0 0 0 2 3 (41614309121560) true = box27704_11_gram8_right := by decide +kernel

private def box27704_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram8_left.bind (run row27704Orientation.signs 32 0x10b550b4b184b08454b350b1b451b1a554a1a481ba90b980b480a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a03242814231a3212130))).map Grid.toRows)
private def box27704_11_gram9_run0 : Option (Grid 12) := box27704_11_gram9_run0Rows.map Grid.ofRows
private theorem box27704_11_gram9_run0_eq : (box27704_11_gram8_left.bind (run row27704Orientation.signs 32 0x10b550b4b184b08454b350b1b451b1a554a1a481ba90b980b480a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a03242814231a3212130)) = box27704_11_gram9_run0 := by decide +kernel

private def box27704_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram9_run0.bind (run row27704Orientation.signs 1 0x10b5))).map Grid.toRows)
private def box27704_11_gram9_run32 : Option (Grid 12) := box27704_11_gram9_run32Rows.map Grid.ofRows
private theorem box27704_11_gram9_run32_eq : (box27704_11_gram9_run0.bind (run row27704Orientation.signs 1 0x10b5)) = box27704_11_gram9_run32 := by decide +kernel

private theorem box27704_11_gram9_run : box27704_11_gram8_left.bind (run row27704Orientation.signs 33 0x10b550b4b184b08454b350b1b451b1a554a1a481ba90b980b480a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a03242814231a3212130) = box27704_11_gram9_run32 :=
  run_from_eq row27704Orientation.signs 32 1 0x10b550b4b184b08454b350b1b451b1a554a1a481ba90b980b480a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a03242814231a3212130 box27704_11_gram9_run0_eq (box27704_11_gram9_run32_eq)

def box27704_11_gram9 : Tree 12 := .close 33 0x10b550b4b184b08454b350b1b451b1a554a1a481ba90b980b480a0b9a1b5b132b032a081ba90b980b940a1b5b263b482ba32b432b132b032a03242814231a3212130
private theorem box27704_11_gram9_checked : box27704_11_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram9_run (by decide +kernel)

private def box27704_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram8_right.bind (run row27704Orientation.signs 13 0x42a7a481a2b8a1b5ba21a1b5b263ba32b1324281a32182302130))).map Grid.toRows)
private def box27704_11_gram10_run0 : Option (Grid 12) := box27704_11_gram10_run0Rows.map Grid.ofRows
private theorem box27704_11_gram10_run0_eq : (box27704_11_gram8_right.bind (run row27704Orientation.signs 13 0x42a7a481a2b8a1b5ba21a1b5b263ba32b1324281a32182302130)) = box27704_11_gram10_run0 := by decide +kernel

private theorem box27704_11_gram10_run : box27704_11_gram8_right.bind (run row27704Orientation.signs 13 0x42a7a481a2b8a1b5ba21a1b5b263ba32b1324281a32182302130) = box27704_11_gram10_run0 :=
  box27704_11_gram10_run0_eq

def box27704_11_gram10 : Tree 12 := .close 13 0x42a7a481a2b8a1b5ba21a1b5b263ba32b1324281a32182302130
private theorem box27704_11_gram10_checked : box27704_11_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram10_run (by decide +kernel)

def box27704_11_gram8 : Tree 12 := .split 10 0x4380b481849040818490b0989083a08140818130 2 3 (41614309121560) box27704_11_gram9 box27704_11_gram10
private theorem box27704_11_gram8_checked : box27704_11_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram8_run box27704_11_gram8_left_eq box27704_11_gram8_right_eq box27704_11_gram9_checked box27704_11_gram10_checked

def box27704_11_gram4 : Tree 12 := .split 5 0xb132a28782b6b2638230 0 8 (51948717060130) box27704_11_gram5 box27704_11_gram8
private theorem box27704_11_gram4_checked : box27704_11_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram4_run box27704_11_gram4_left_eq box27704_11_gram4_right_eq box27704_11_gram5_checked box27704_11_gram8_checked

private def box27704_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram3_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_11_gram11_run0 : Option (Grid 12) := box27704_11_gram11_run0Rows.map Grid.ofRows
private theorem box27704_11_gram11_run0_eq : (box27704_11_gram3_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_11_gram11_run0 := by decide +kernel

private theorem box27704_11_gram11_run : box27704_11_gram3_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_11_gram11_run0 :=
  box27704_11_gram11_run0_eq

private def box27704_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram11_run0 0 0 0 8 (51948717060130) false).map Grid.toRows)
private def box27704_11_gram11_left : Option (Grid 12) := box27704_11_gram11_leftRows.map Grid.ofRows
private theorem box27704_11_gram11_left_eq : splitChild? row27704Orientation.signs box27704_11_gram11_run0 0 0 0 8 (51948717060130) false = box27704_11_gram11_left := by decide +kernel

private def box27704_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram11_run0 0 0 0 8 (51948717060130) true).map Grid.toRows)
private def box27704_11_gram11_right : Option (Grid 12) := box27704_11_gram11_rightRows.map Grid.ofRows
private theorem box27704_11_gram11_right_eq : splitChild? row27704Orientation.signs box27704_11_gram11_run0 0 0 0 8 (51948717060130) true = box27704_11_gram11_right := by decide +kernel

private def box27704_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram11_left.bind (run row27704Orientation.signs 11 0xba81849061b2b132b263b29690834081923184909180))).map Grid.toRows)
private def box27704_11_gram12_run0 : Option (Grid 12) := box27704_11_gram12_run0Rows.map Grid.ofRows
private theorem box27704_11_gram12_run0_eq : (box27704_11_gram11_left.bind (run row27704Orientation.signs 11 0xba81849061b2b132b263b29690834081923184909180)) = box27704_11_gram12_run0 := by decide +kernel

private theorem box27704_11_gram12_run : box27704_11_gram11_left.bind (run row27704Orientation.signs 11 0xba81849061b2b132b263b29690834081923184909180) = box27704_11_gram12_run0 :=
  box27704_11_gram12_run0_eq

private def box27704_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram12_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box27704_11_gram12_left : Option (Grid 12) := box27704_11_gram12_leftRows.map Grid.ofRows
private theorem box27704_11_gram12_left_eq : splitChild? row27704Orientation.signs box27704_11_gram12_run0 0 0 2 3 (73850986554486) false = box27704_11_gram12_left := by decide +kernel

private def box27704_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram12_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box27704_11_gram12_right : Option (Grid 12) := box27704_11_gram12_rightRows.map Grid.ofRows
private theorem box27704_11_gram12_right_eq : splitChild? row27704Orientation.signs box27704_11_gram12_run0 0 0 2 3 (73850986554486) true = box27704_11_gram12_right := by decide +kernel

private def box27704_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram12_left.bind (run row27704Orientation.signs 25 0x42a74281a480a2b882969283a032a081ba218621a321a2b88296a1b5b132ba218621a287a1b5b263b1326132923182302130))).map Grid.toRows)
private def box27704_11_gram13_run0 : Option (Grid 12) := box27704_11_gram13_run0Rows.map Grid.ofRows
private theorem box27704_11_gram13_run0_eq : (box27704_11_gram12_left.bind (run row27704Orientation.signs 25 0x42a74281a480a2b882969283a032a081ba218621a321a2b88296a1b5b132ba218621a287a1b5b263b1326132923182302130)) = box27704_11_gram13_run0 := by decide +kernel

private theorem box27704_11_gram13_run : box27704_11_gram12_left.bind (run row27704Orientation.signs 25 0x42a74281a480a2b882969283a032a081ba218621a321a2b88296a1b5b132ba218621a287a1b5b263b1326132923182302130) = box27704_11_gram13_run0 :=
  box27704_11_gram13_run0_eq

def box27704_11_gram13 : Tree 12 := .close 25 0x42a74281a480a2b882969283a032a081ba218621a321a2b88296a1b5b132ba218621a287a1b5b263b1326132923182302130
private theorem box27704_11_gram13_checked : box27704_11_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram13_run (by decide +kernel)

private def box27704_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram12_right.bind (run row27704Orientation.signs 4 0xb263b13261322130))).map Grid.toRows)
private def box27704_11_gram14_run0 : Option (Grid 12) := box27704_11_gram14_run0Rows.map Grid.ofRows
private theorem box27704_11_gram14_run0_eq : (box27704_11_gram12_right.bind (run row27704Orientation.signs 4 0xb263b13261322130)) = box27704_11_gram14_run0 := by decide +kernel

private theorem box27704_11_gram14_run : box27704_11_gram12_right.bind (run row27704Orientation.signs 4 0xb263b13261322130) = box27704_11_gram14_run0 :=
  box27704_11_gram14_run0_eq

private def box27704_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram14_run0 0 0 0 8 (40786402991446) false).map Grid.toRows)
private def box27704_11_gram14_left : Option (Grid 12) := box27704_11_gram14_leftRows.map Grid.ofRows
private theorem box27704_11_gram14_left_eq : splitChild? row27704Orientation.signs box27704_11_gram14_run0 0 0 0 8 (40786402991446) false = box27704_11_gram14_left := by decide +kernel

private def box27704_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram14_run0 0 0 0 8 (40786402991446) true).map Grid.toRows)
private def box27704_11_gram14_right : Option (Grid 12) := box27704_11_gram14_rightRows.map Grid.ofRows
private theorem box27704_11_gram14_right_eq : splitChild? row27704Orientation.signs box27704_11_gram14_run0 0 0 0 8 (40786402991446) true = box27704_11_gram14_right := by decide +kernel

private def box27704_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram14_left.bind (run row27704Orientation.signs 32 0xa274a472a261a4804280a6b842a78296a165a27465b3a0824281a0819231ba21a62186218490a480a6b865b8a2b8a2878296a1b5b193619391839083b182a082ba81a081408185415431923186214380918082308130))).map Grid.toRows)
private def box27704_11_gram15_run0 : Option (Grid 12) := box27704_11_gram15_run0Rows.map Grid.ofRows
private theorem box27704_11_gram15_run0_eq : (box27704_11_gram14_left.bind (run row27704Orientation.signs 32 0xa274a472a261a4804280a6b842a78296a165a27465b3a0824281a0819231ba21a62186218490a480a6b865b8a2b8a2878296a1b5b193619391839083b182a082ba81a081408185415431923186214380918082308130)) = box27704_11_gram15_run0 := by decide +kernel

private def box27704_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram15_run0.bind (run row27704Orientation.signs 11 0xa274a472a261a4804280a6b842a78296a165a27465b3))).map Grid.toRows)
private def box27704_11_gram15_run32 : Option (Grid 12) := box27704_11_gram15_run32Rows.map Grid.ofRows
private theorem box27704_11_gram15_run32_eq : (box27704_11_gram15_run0.bind (run row27704Orientation.signs 11 0xa274a472a261a4804280a6b842a78296a165a27465b3)) = box27704_11_gram15_run32 := by decide +kernel

private theorem box27704_11_gram15_run : box27704_11_gram14_left.bind (run row27704Orientation.signs 43 0xa274a472a261a4804280a6b842a78296a165a27465b3a0824281a0819231ba21a62186218490a480a6b865b8a2b8a2878296a1b5b193619391839083b182a082ba81a081408185415431923186214380918082308130) = box27704_11_gram15_run32 :=
  run_from_eq row27704Orientation.signs 32 11 0xa274a472a261a4804280a6b842a78296a165a27465b3a0824281a0819231ba21a62186218490a480a6b865b8a2b8a2878296a1b5b193619391839083b182a082ba81a081408185415431923186214380918082308130 box27704_11_gram15_run0_eq (box27704_11_gram15_run32_eq)

def box27704_11_gram15 : Tree 12 := .close 43 0xa274a472a261a4804280a6b842a78296a165a27465b3a0824281a0819231ba21a62186218490a480a6b865b8a2b8a2878296a1b5b193619391839083b182a082ba81a081408185415431923186214380918082308130
private theorem box27704_11_gram15_checked : box27704_11_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram15_run (by decide +kernel)

private def box27704_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram14_right.bind (run row27704Orientation.signs 28 0xa084a082a472a281a165a27465b3a6218490a480a6b865b8a287a1b59083b182a082ba81a6814281a0814081854154318621438082308130))).map Grid.toRows)
private def box27704_11_gram16_run0 : Option (Grid 12) := box27704_11_gram16_run0Rows.map Grid.ofRows
private theorem box27704_11_gram16_run0_eq : (box27704_11_gram14_right.bind (run row27704Orientation.signs 28 0xa084a082a472a281a165a27465b3a6218490a480a6b865b8a287a1b59083b182a082ba81a6814281a0814081854154318621438082308130)) = box27704_11_gram16_run0 := by decide +kernel

private theorem box27704_11_gram16_run : box27704_11_gram14_right.bind (run row27704Orientation.signs 28 0xa084a082a472a281a165a27465b3a6218490a480a6b865b8a287a1b59083b182a082ba81a6814281a0814081854154318621438082308130) = box27704_11_gram16_run0 :=
  box27704_11_gram16_run0_eq

def box27704_11_gram16 : Tree 12 := .close 28 0xa084a082a472a281a165a27465b3a6218490a480a6b865b8a287a1b59083b182a082ba81a6814281a0814081854154318621438082308130
private theorem box27704_11_gram16_checked : box27704_11_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram16_run (by decide +kernel)

def box27704_11_gram14 : Tree 12 := .split 4 0xb263b13261322130 0 8 (40786402991446) box27704_11_gram15 box27704_11_gram16
private theorem box27704_11_gram14_checked : box27704_11_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram14_run box27704_11_gram14_left_eq box27704_11_gram14_right_eq box27704_11_gram15_checked box27704_11_gram16_checked

def box27704_11_gram12 : Tree 12 := .split 11 0xba81849061b2b132b263b29690834081923184909180 2 3 (73850986554486) box27704_11_gram13 box27704_11_gram14
private theorem box27704_11_gram12_checked : box27704_11_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram12_run box27704_11_gram12_left_eq box27704_11_gram12_right_eq box27704_11_gram13_checked box27704_11_gram14_checked

private def box27704_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram11_right.bind (run row27704Orientation.signs 15 0x849061b2b13240818490b26340818490b296908340819231849091808130))).map Grid.toRows)
private def box27704_11_gram17_run0 : Option (Grid 12) := box27704_11_gram17_run0Rows.map Grid.ofRows
private theorem box27704_11_gram17_run0_eq : (box27704_11_gram11_right.bind (run row27704Orientation.signs 15 0x849061b2b13240818490b26340818490b296908340819231849091808130)) = box27704_11_gram17_run0 := by decide +kernel

private theorem box27704_11_gram17_run : box27704_11_gram11_right.bind (run row27704Orientation.signs 15 0x849061b2b13240818490b26340818490b296908340819231849091808130) = box27704_11_gram17_run0 :=
  box27704_11_gram17_run0_eq

private def box27704_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram17_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box27704_11_gram17_left : Option (Grid 12) := box27704_11_gram17_leftRows.map Grid.ofRows
private theorem box27704_11_gram17_left_eq : splitChild? row27704Orientation.signs box27704_11_gram17_run0 0 0 2 3 (73850986554486) false = box27704_11_gram17_left := by decide +kernel

private def box27704_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram17_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box27704_11_gram17_right : Option (Grid 12) := box27704_11_gram17_rightRows.map Grid.ofRows
private theorem box27704_11_gram17_right_eq : splitChild? row27704Orientation.signs box27704_11_gram17_run0 0 0 2 3 (73850986554486) true = box27704_11_gram17_right := by decide +kernel

private def box27704_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram17_left.bind (run row27704Orientation.signs 32 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281ba21a1b5a274a481ba21a480a1b5a274a082ba21a480a274a082a481a281a081a480a1b5a082ba81a081a2b8a1b5b182b132ba81a287b263b132428182302130))).map Grid.toRows)
private def box27704_11_gram18_run0 : Option (Grid 12) := box27704_11_gram18_run0Rows.map Grid.ofRows
private theorem box27704_11_gram18_run0_eq : (box27704_11_gram17_left.bind (run row27704Orientation.signs 32 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281ba21a1b5a274a481ba21a480a1b5a274a082ba21a480a274a082a481a281a081a480a1b5a082ba81a081a2b8a1b5b182b132ba81a287b263b132428182302130)) = box27704_11_gram18_run0 := by decide +kernel

private def box27704_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram18_run0.bind (run row27704Orientation.signs 17 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281))).map Grid.toRows)
private def box27704_11_gram18_run32 : Option (Grid 12) := box27704_11_gram18_run32Rows.map Grid.ofRows
private theorem box27704_11_gram18_run32_eq : (box27704_11_gram18_run0.bind (run row27704Orientation.signs 17 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281)) = box27704_11_gram18_run32 := by decide +kernel

private theorem box27704_11_gram18_run : box27704_11_gram17_left.bind (run row27704Orientation.signs 49 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281ba21a1b5a274a481ba21a480a1b5a274a082ba21a480a274a082a481a281a081a480a1b5a082ba81a081a2b8a1b5b182b132ba81a287b263b132428182302130) = box27704_11_gram18_run32 :=
  run_from_eq row27704Orientation.signs 32 17 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281ba21a1b5a274a481ba21a480a1b5a274a082ba21a480a274a082a481a281a081a480a1b5a082ba81a081a2b8a1b5b182b132ba81a287b263b132428182302130 box27704_11_gram18_run0_eq (box27704_11_gram18_run32_eq)

def box27704_11_gram18 : Tree 12 := .close 49 0xa184a472a481a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472a481a281ba21a1b5a274a481ba21a480a1b5a274a082ba21a480a274a082a481a281a081a480a1b5a082ba81a081a2b8a1b5b182b132ba81a287b263b132428182302130
private theorem box27704_11_gram18_checked : box27704_11_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram18_run (by decide +kernel)

private def box27704_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram17_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b13261322130))).map Grid.toRows)
private def box27704_11_gram19_run0 : Option (Grid 12) := box27704_11_gram19_run0Rows.map Grid.ofRows
private theorem box27704_11_gram19_run0_eq : (box27704_11_gram17_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b13261322130)) = box27704_11_gram19_run0 := by decide +kernel

private theorem box27704_11_gram19_run : box27704_11_gram17_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b13261322130) = box27704_11_gram19_run0 :=
  box27704_11_gram19_run0_eq

private def box27704_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram19_run0 0 0 0 8 (63111031128814) false).map Grid.toRows)
private def box27704_11_gram19_left : Option (Grid 12) := box27704_11_gram19_leftRows.map Grid.ofRows
private theorem box27704_11_gram19_left_eq : splitChild? row27704Orientation.signs box27704_11_gram19_run0 0 0 0 8 (63111031128814) false = box27704_11_gram19_left := by decide +kernel

private def box27704_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram19_run0 0 0 0 8 (63111031128814) true).map Grid.toRows)
private def box27704_11_gram19_right : Option (Grid 12) := box27704_11_gram19_rightRows.map Grid.ofRows
private theorem box27704_11_gram19_right_eq : splitChild? row27704Orientation.signs box27704_11_gram19_run0 0 0 0 8 (63111031128814) true = box27704_11_gram19_right := by decide +kernel

private def box27704_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram19_left.bind (run row27704Orientation.signs 21 0xa472a481a281a16565b3a621a6b865b8a287a1b5b1828742a68142818541543186218490438082308130))).map Grid.toRows)
private def box27704_11_gram20_run0 : Option (Grid 12) := box27704_11_gram20_run0Rows.map Grid.ofRows
private theorem box27704_11_gram20_run0_eq : (box27704_11_gram19_left.bind (run row27704Orientation.signs 21 0xa472a481a281a16565b3a621a6b865b8a287a1b5b1828742a68142818541543186218490438082308130)) = box27704_11_gram20_run0 := by decide +kernel

private theorem box27704_11_gram20_run : box27704_11_gram19_left.bind (run row27704Orientation.signs 21 0xa472a481a281a16565b3a621a6b865b8a287a1b5b1828742a68142818541543186218490438082308130) = box27704_11_gram20_run0 :=
  box27704_11_gram20_run0_eq

def box27704_11_gram20 : Tree 12 := .close 21 0xa472a481a281a16565b3a621a6b865b8a287a1b5b1828742a68142818541543186218490438082308130
private theorem box27704_11_gram20_checked : box27704_11_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram20_run (by decide +kernel)

private def box27704_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram19_right.bind (run row27704Orientation.signs 27 0xa274a472a281a490a1b5a274a082ba32a490a274a382a0824281a4908490a480a287a083908387424281a08140818741849082308130))).map Grid.toRows)
private def box27704_11_gram21_run0 : Option (Grid 12) := box27704_11_gram21_run0Rows.map Grid.ofRows
private theorem box27704_11_gram21_run0_eq : (box27704_11_gram19_right.bind (run row27704Orientation.signs 27 0xa274a472a281a490a1b5a274a082ba32a490a274a382a0824281a4908490a480a287a083908387424281a08140818741849082308130)) = box27704_11_gram21_run0 := by decide +kernel

private theorem box27704_11_gram21_run : box27704_11_gram19_right.bind (run row27704Orientation.signs 27 0xa274a472a281a490a1b5a274a082ba32a490a274a382a0824281a4908490a480a287a083908387424281a08140818741849082308130) = box27704_11_gram21_run0 :=
  box27704_11_gram21_run0_eq

def box27704_11_gram21 : Tree 12 := .close 27 0xa274a472a281a490a1b5a274a082ba32a490a274a382a0824281a4908490a480a287a083908387424281a08140818741849082308130
private theorem box27704_11_gram21_checked : box27704_11_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram21_run (by decide +kernel)

def box27704_11_gram19 : Tree 12 := .split 5 0xa1b5ba81b13261322130 0 8 (63111031128814) box27704_11_gram20 box27704_11_gram21
private theorem box27704_11_gram19_checked : box27704_11_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram19_run box27704_11_gram19_left_eq box27704_11_gram19_right_eq box27704_11_gram20_checked box27704_11_gram21_checked

def box27704_11_gram17 : Tree 12 := .split 15 0x849061b2b13240818490b26340818490b296908340819231849091808130 2 3 (73850986554486) box27704_11_gram18 box27704_11_gram19
private theorem box27704_11_gram17_checked : box27704_11_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram17_run box27704_11_gram17_left_eq box27704_11_gram17_right_eq box27704_11_gram18_checked box27704_11_gram19_checked

def box27704_11_gram11 : Tree 12 := .split 1 0x2130 0 8 (51948717060130) box27704_11_gram12 box27704_11_gram17
private theorem box27704_11_gram11_checked : box27704_11_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram11_run box27704_11_gram11_left_eq box27704_11_gram11_right_eq box27704_11_gram12_checked box27704_11_gram17_checked

def box27704_11_gram3 : Tree 12 := .split 1 0xb083 2 3 (57732647838023) box27704_11_gram4 box27704_11_gram11
private theorem box27704_11_gram3_checked : box27704_11_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram3_run box27704_11_gram3_left_eq box27704_11_gram3_right_eq box27704_11_gram4_checked box27704_11_gram11_checked

private def box27704_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_11_gram22_run0 : Option (Grid 12) := box27704_11_gram22_run0Rows.map Grid.ofRows
private theorem box27704_11_gram22_run0_eq : (box27704_11_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_11_gram22_run0 := by decide +kernel

private theorem box27704_11_gram22_run : box27704_11_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_11_gram22_run0 :=
  box27704_11_gram22_run0_eq

private def box27704_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram22_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box27704_11_gram22_left : Option (Grid 12) := box27704_11_gram22_leftRows.map Grid.ofRows
private theorem box27704_11_gram22_left_eq : splitChild? row27704Orientation.signs box27704_11_gram22_run0 0 0 2 3 (57732647838023) false = box27704_11_gram22_left := by decide +kernel

private def box27704_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram22_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box27704_11_gram22_right : Option (Grid 12) := box27704_11_gram22_rightRows.map Grid.ofRows
private theorem box27704_11_gram22_right_eq : splitChild? row27704Orientation.signs box27704_11_gram22_run0 0 0 2 3 (57732647838023) true = box27704_11_gram22_right := by decide +kernel

private def box27704_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram22_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130))).map Grid.toRows)
private def box27704_11_gram23_run0 : Option (Grid 12) := box27704_11_gram23_run0Rows.map Grid.ofRows
private theorem box27704_11_gram23_run0_eq : (box27704_11_gram22_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130)) = box27704_11_gram23_run0 := by decide +kernel

private theorem box27704_11_gram23_run : box27704_11_gram22_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130) = box27704_11_gram23_run0 :=
  box27704_11_gram23_run0_eq

private def box27704_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram23_run0 0 0 0 8 (96597973334866) false).map Grid.toRows)
private def box27704_11_gram23_left : Option (Grid 12) := box27704_11_gram23_leftRows.map Grid.ofRows
private theorem box27704_11_gram23_left_eq : splitChild? row27704Orientation.signs box27704_11_gram23_run0 0 0 0 8 (96597973334866) false = box27704_11_gram23_left := by decide +kernel

private def box27704_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram23_run0 0 0 0 8 (96597973334866) true).map Grid.toRows)
private def box27704_11_gram23_right : Option (Grid 12) := box27704_11_gram23_rightRows.map Grid.ofRows
private theorem box27704_11_gram23_right_eq : splitChild? row27704Orientation.signs box27704_11_gram23_run0 0 0 0 8 (96597973334866) true = box27704_11_gram23_right := by decide +kernel

private def box27704_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram23_left.bind (run row27704Orientation.signs 12 0x84904081849043804310b481408184909083408187418130))).map Grid.toRows)
private def box27704_11_gram24_run0 : Option (Grid 12) := box27704_11_gram24_run0Rows.map Grid.ofRows
private theorem box27704_11_gram24_run0_eq : (box27704_11_gram23_left.bind (run row27704Orientation.signs 12 0x84904081849043804310b481408184909083408187418130)) = box27704_11_gram24_run0 := by decide +kernel

private theorem box27704_11_gram24_run : box27704_11_gram23_left.bind (run row27704Orientation.signs 12 0x84904081849043804310b481408184909083408187418130) = box27704_11_gram24_run0 :=
  box27704_11_gram24_run0_eq

private def box27704_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram24_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box27704_11_gram24_left : Option (Grid 12) := box27704_11_gram24_leftRows.map Grid.ofRows
private theorem box27704_11_gram24_left_eq : splitChild? row27704Orientation.signs box27704_11_gram24_run0 0 0 2 3 (41614309121560) false = box27704_11_gram24_left := by decide +kernel

private def box27704_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram24_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box27704_11_gram24_right : Option (Grid 12) := box27704_11_gram24_rightRows.map Grid.ofRows
private theorem box27704_11_gram24_right_eq : splitChild? row27704Orientation.signs box27704_11_gram24_run0 0 0 2 3 (41614309121560) true = box27704_11_gram24_right := by decide +kernel

private def box27704_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram24_left.bind (run row27704Orientation.signs 32 0x842042a7a2b582b552b3a48152818541534154b052b050a8b084b482a081b451854142a7a1b5ba3254a1a481a381a2b8a1b5ba32b132b032a032a381a287a1b5b263b13282302130))).map Grid.toRows)
private def box27704_11_gram25_run0 : Option (Grid 12) := box27704_11_gram25_run0Rows.map Grid.ofRows
private theorem box27704_11_gram25_run0_eq : (box27704_11_gram24_left.bind (run row27704Orientation.signs 32 0x842042a7a2b582b552b3a48152818541534154b052b050a8b084b482a081b451854142a7a1b5ba3254a1a481a381a2b8a1b5ba32b132b032a032a381a287a1b5b263b13282302130)) = box27704_11_gram25_run0 := by decide +kernel

private def box27704_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram25_run0.bind (run row27704Orientation.signs 4 0x842042a7a2b582b5))).map Grid.toRows)
private def box27704_11_gram25_run32 : Option (Grid 12) := box27704_11_gram25_run32Rows.map Grid.ofRows
private theorem box27704_11_gram25_run32_eq : (box27704_11_gram25_run0.bind (run row27704Orientation.signs 4 0x842042a7a2b582b5)) = box27704_11_gram25_run32 := by decide +kernel

private theorem box27704_11_gram25_run : box27704_11_gram24_left.bind (run row27704Orientation.signs 36 0x842042a7a2b582b552b3a48152818541534154b052b050a8b084b482a081b451854142a7a1b5ba3254a1a481a381a2b8a1b5ba32b132b032a032a381a287a1b5b263b13282302130) = box27704_11_gram25_run32 :=
  run_from_eq row27704Orientation.signs 32 4 0x842042a7a2b582b552b3a48152818541534154b052b050a8b084b482a081b451854142a7a1b5ba3254a1a481a381a2b8a1b5ba32b132b032a032a381a287a1b5b263b13282302130 box27704_11_gram25_run0_eq (box27704_11_gram25_run32_eq)

def box27704_11_gram25 : Tree 12 := .close 36 0x842042a7a2b582b552b3a48152818541534154b052b050a8b084b482a081b451854142a7a1b5ba3254a1a481a381a2b8a1b5ba32b132b032a032a381a287a1b5b263b13282302130
private theorem box27704_11_gram25_checked : box27704_11_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram25_run (by decide +kernel)

private def box27704_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram24_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132428182302130))).map Grid.toRows)
private def box27704_11_gram26_run0 : Option (Grid 12) := box27704_11_gram26_run0Rows.map Grid.ofRows
private theorem box27704_11_gram26_run0_eq : (box27704_11_gram24_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132428182302130)) = box27704_11_gram26_run0 := by decide +kernel

private theorem box27704_11_gram26_run : box27704_11_gram24_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132428182302130) = box27704_11_gram26_run0 :=
  box27704_11_gram26_run0_eq

def box27704_11_gram26 : Tree 12 := .close 9 0x42a7a481a281a1b5ba81b132428182302130
private theorem box27704_11_gram26_checked : box27704_11_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram26_run (by decide +kernel)

def box27704_11_gram24 : Tree 12 := .split 12 0x84904081849043804310b481408184909083408187418130 2 3 (41614309121560) box27704_11_gram25 box27704_11_gram26
private theorem box27704_11_gram24_checked : box27704_11_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram24_run box27704_11_gram24_left_eq box27704_11_gram24_right_eq box27704_11_gram25_checked box27704_11_gram26_checked

private def box27704_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram23_right.bind (run row27704Orientation.signs 5 0x87418490918090838130))).map Grid.toRows)
private def box27704_11_gram27_run0 : Option (Grid 12) := box27704_11_gram27_run0Rows.map Grid.ofRows
private theorem box27704_11_gram27_run0_eq : (box27704_11_gram23_right.bind (run row27704Orientation.signs 5 0x87418490918090838130)) = box27704_11_gram27_run0 := by decide +kernel

private theorem box27704_11_gram27_run : box27704_11_gram23_right.bind (run row27704Orientation.signs 5 0x87418490918090838130) = box27704_11_gram27_run0 :=
  box27704_11_gram27_run0_eq

private def box27704_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram27_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box27704_11_gram27_left : Option (Grid 12) := box27704_11_gram27_leftRows.map Grid.ofRows
private theorem box27704_11_gram27_left_eq : splitChild? row27704Orientation.signs box27704_11_gram27_run0 0 0 2 3 (41614309121560) false = box27704_11_gram27_left := by decide +kernel

private def box27704_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram27_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box27704_11_gram27_right : Option (Grid 12) := box27704_11_gram27_rightRows.map Grid.ofRows
private theorem box27704_11_gram27_right_eq : splitChild? row27704Orientation.signs box27704_11_gram27_run0 0 0 2 3 (41614309121560) true = box27704_11_gram27_right := by decide +kernel

private def box27704_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram27_left.bind (run row27704Orientation.signs 14 0xa2b8a1b5a091ba81a1b5b132ba81a287b2637182b132b03282302130))).map Grid.toRows)
private def box27704_11_gram28_run0 : Option (Grid 12) := box27704_11_gram28_run0Rows.map Grid.ofRows
private theorem box27704_11_gram28_run0_eq : (box27704_11_gram27_left.bind (run row27704Orientation.signs 14 0xa2b8a1b5a091ba81a1b5b132ba81a287b2637182b132b03282302130)) = box27704_11_gram28_run0 := by decide +kernel

private theorem box27704_11_gram28_run : box27704_11_gram27_left.bind (run row27704Orientation.signs 14 0xa2b8a1b5a091ba81a1b5b132ba81a287b2637182b132b03282302130) = box27704_11_gram28_run0 :=
  box27704_11_gram28_run0_eq

private def box27704_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram28_run0 0 0 0 8 (107760287403550) false).map Grid.toRows)
private def box27704_11_gram28_left : Option (Grid 12) := box27704_11_gram28_leftRows.map Grid.ofRows
private theorem box27704_11_gram28_left_eq : splitChild? row27704Orientation.signs box27704_11_gram28_run0 0 0 0 8 (107760287403550) false = box27704_11_gram28_left := by decide +kernel

private def box27704_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram28_run0 0 0 0 8 (107760287403550) true).map Grid.toRows)
private def box27704_11_gram28_right : Option (Grid 12) := box27704_11_gram28_rightRows.map Grid.ofRows
private theorem box27704_11_gram28_right_eq : splitChild? row27704Orientation.signs box27704_11_gram28_run0 0 0 0 8 (107760287403550) true = box27704_11_gram28_right := by decide +kernel

private def box27704_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram28_left.bind (run row27704Orientation.signs 32 0xb482b452543252814281b451825185418490438021808240431042a752b354a1a4814281408152b0849050a9a2b8b0a8a1b5ba32a08140818490a3809510a2b8a287a1b59083b182ba32a381a0814081874195318490918082308130))).map Grid.toRows)
private def box27704_11_gram29_run0 : Option (Grid 12) := box27704_11_gram29_run0Rows.map Grid.ofRows
private theorem box27704_11_gram29_run0_eq : (box27704_11_gram28_left.bind (run row27704Orientation.signs 32 0xb482b452543252814281b451825185418490438021808240431042a752b354a1a4814281408152b0849050a9a2b8b0a8a1b5ba32a08140818490a3809510a2b8a287a1b59083b182ba32a381a0814081874195318490918082308130)) = box27704_11_gram29_run0 := by decide +kernel

private def box27704_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram29_run0.bind (run row27704Orientation.signs 14 0xb482b452543252814281b451825185418490438021808240431042a7))).map Grid.toRows)
private def box27704_11_gram29_run32 : Option (Grid 12) := box27704_11_gram29_run32Rows.map Grid.ofRows
private theorem box27704_11_gram29_run32_eq : (box27704_11_gram29_run0.bind (run row27704Orientation.signs 14 0xb482b452543252814281b451825185418490438021808240431042a7)) = box27704_11_gram29_run32 := by decide +kernel

private theorem box27704_11_gram29_run : box27704_11_gram28_left.bind (run row27704Orientation.signs 46 0xb482b452543252814281b451825185418490438021808240431042a752b354a1a4814281408152b0849050a9a2b8b0a8a1b5ba32a08140818490a3809510a2b8a287a1b59083b182ba32a381a0814081874195318490918082308130) = box27704_11_gram29_run32 :=
  run_from_eq row27704Orientation.signs 32 14 0xb482b452543252814281b451825185418490438021808240431042a752b354a1a4814281408152b0849050a9a2b8b0a8a1b5ba32a08140818490a3809510a2b8a287a1b59083b182ba32a381a0814081874195318490918082308130 box27704_11_gram29_run0_eq (box27704_11_gram29_run32_eq)

def box27704_11_gram29 : Tree 12 := .close 46 0xb482b452543252814281b451825185418490438021808240431042a752b354a1a4814281408152b0849050a9a2b8b0a8a1b5ba32a08140818490a3809510a2b8a287a1b59083b182ba32a381a0814081874195318490918082308130
private theorem box27704_11_gram29_checked : box27704_11_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram29_run (by decide +kernel)

private def box27704_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram28_right.bind (run row27704Orientation.signs 32 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8a287a1b5ba32b032a981a0814081874195318490a3809180951050a9a2b8a287a1b59083b263b382b1827182ba32a381a0814081874195318490918082308130))).map Grid.toRows)
private def box27704_11_gram30_run0 : Option (Grid 12) := box27704_11_gram30_run0Rows.map Grid.ofRows
private theorem box27704_11_gram30_run0_eq : (box27704_11_gram28_right.bind (run row27704Orientation.signs 32 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8a287a1b5ba32b032a981a0814081874195318490a3809180951050a9a2b8a287a1b59083b263b382b1827182ba32a381a0814081874195318490918082308130)) = box27704_11_gram30_run0 := by decide +kernel

private def box27704_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram30_run0.bind (run row27704Orientation.signs 32 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8))).map Grid.toRows)
private def box27704_11_gram30_run32 : Option (Grid 12) := box27704_11_gram30_run32Rows.map Grid.ofRows
private theorem box27704_11_gram30_run32_eq : (box27704_11_gram30_run0.bind (run row27704Orientation.signs 32 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8)) = box27704_11_gram30_run32 := by decide +kernel

private def box27704_11_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram30_run32.bind (run row27704Orientation.signs 19 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7))).map Grid.toRows)
private def box27704_11_gram30_run64 : Option (Grid 12) := box27704_11_gram30_run64Rows.map Grid.ofRows
private theorem box27704_11_gram30_run64_eq : (box27704_11_gram30_run32.bind (run row27704Orientation.signs 19 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7)) = box27704_11_gram30_run64 := by decide +kernel

private theorem box27704_11_gram30_run : box27704_11_gram28_right.bind (run row27704Orientation.signs 83 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8a287a1b5ba32b032a981a0814081874195318490a3809180951050a9a2b8a287a1b59083b263b382b1827182ba32a381a0814081874195318490918082308130) = box27704_11_gram30_run64 :=
  run_from_eq row27704Orientation.signs 32 51 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8a287a1b5ba32b032a981a0814081874195318490a3809180951050a9a2b8a287a1b59083b263b382b1827182ba32a381a0814081874195318490918082308130 box27704_11_gram30_run0_eq (run_from_eq row27704Orientation.signs 32 19 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8 box27704_11_gram30_run32_eq (box27704_11_gram30_run64_eq))

def box27704_11_gram30 : Tree 12 := .close 83 0x8074708287a170814081824042a7a1b582b47184ba3287a1a481a3814281a251a380b45042a7a1b571a4b053b482ba32503254a1a481a381a081b451a251a4908490a38042a7a1b552b3b382b182ba3254a1a481a381a081408152b08490a38050a9a2b8b0a8a287a1b5ba32b032a981a0814081874195318490a3809180951050a9a2b8a287a1b59083b263b382b1827182ba32a381a0814081874195318490918082308130
private theorem box27704_11_gram30_checked : box27704_11_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram30_run (by decide +kernel)

def box27704_11_gram28 : Tree 12 := .split 14 0xa2b8a1b5a091ba81a1b5b132ba81a287b2637182b132b03282302130 0 8 (107760287403550) box27704_11_gram29 box27704_11_gram30
private theorem box27704_11_gram28_checked : box27704_11_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram28_run box27704_11_gram28_left_eq box27704_11_gram28_right_eq box27704_11_gram29_checked box27704_11_gram30_checked

private def box27704_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram27_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132428182302130))).map Grid.toRows)
private def box27704_11_gram31_run0 : Option (Grid 12) := box27704_11_gram31_run0Rows.map Grid.ofRows
private theorem box27704_11_gram31_run0_eq : (box27704_11_gram27_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132428182302130)) = box27704_11_gram31_run0 := by decide +kernel

private theorem box27704_11_gram31_run : box27704_11_gram27_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132428182302130) = box27704_11_gram31_run0 :=
  box27704_11_gram31_run0_eq

def box27704_11_gram31 : Tree 12 := .close 9 0x42a7a481a281a1b5ba81b132428182302130
private theorem box27704_11_gram31_checked : box27704_11_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram31_run (by decide +kernel)

def box27704_11_gram27 : Tree 12 := .split 5 0x87418490918090838130 2 3 (41614309121560) box27704_11_gram28 box27704_11_gram31
private theorem box27704_11_gram27_checked : box27704_11_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram27_run box27704_11_gram27_left_eq box27704_11_gram27_right_eq box27704_11_gram28_checked box27704_11_gram31_checked

def box27704_11_gram23 : Tree 12 := .split 4 0xba81b132b2632130 0 8 (96597973334866) box27704_11_gram24 box27704_11_gram27
private theorem box27704_11_gram23_checked : box27704_11_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram23_run box27704_11_gram23_left_eq box27704_11_gram23_right_eq box27704_11_gram24_checked box27704_11_gram27_checked

private theorem box27704_11_gram32_run : box27704_11_gram22_right.bind (run row27704Orientation.signs 0 0x0) = box27704_11_gram22_right :=
  run_from_zero row27704Orientation.signs 0 box27704_11_gram22_right

private def box27704_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram22_right 0 0 0 8 (96597973334866) false).map Grid.toRows)
private def box27704_11_gram32_left : Option (Grid 12) := box27704_11_gram32_leftRows.map Grid.ofRows
private theorem box27704_11_gram32_left_eq : splitChild? row27704Orientation.signs box27704_11_gram22_right 0 0 0 8 (96597973334866) false = box27704_11_gram32_left := by decide +kernel

private def box27704_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram22_right 0 0 0 8 (96597973334866) true).map Grid.toRows)
private def box27704_11_gram32_right : Option (Grid 12) := box27704_11_gram32_rightRows.map Grid.ofRows
private theorem box27704_11_gram32_right_eq : splitChild? row27704Orientation.signs box27704_11_gram22_right 0 0 0 8 (96597973334866) true = box27704_11_gram32_right := by decide +kernel

private def box27704_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram32_left.bind (run row27704Orientation.signs 12 0x849040818490b26340818490b29692839083408182308130))).map Grid.toRows)
private def box27704_11_gram33_run0 : Option (Grid 12) := box27704_11_gram33_run0Rows.map Grid.ofRows
private theorem box27704_11_gram33_run0_eq : (box27704_11_gram32_left.bind (run row27704Orientation.signs 12 0x849040818490b26340818490b29692839083408182308130)) = box27704_11_gram33_run0 := by decide +kernel

private theorem box27704_11_gram33_run : box27704_11_gram32_left.bind (run row27704Orientation.signs 12 0x849040818490b26340818490b29692839083408182308130) = box27704_11_gram33_run0 :=
  box27704_11_gram33_run0_eq

private def box27704_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram33_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box27704_11_gram33_left : Option (Grid 12) := box27704_11_gram33_leftRows.map Grid.ofRows
private theorem box27704_11_gram33_left_eq : splitChild? row27704Orientation.signs box27704_11_gram33_run0 0 0 2 3 (73850986554486) false = box27704_11_gram33_left := by decide +kernel

private def box27704_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram33_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box27704_11_gram33_right : Option (Grid 12) := box27704_11_gram33_rightRows.map Grid.ofRows
private theorem box27704_11_gram33_right_eq : splitChild? row27704Orientation.signs box27704_11_gram33_run0 0 0 2 3 (73850986554486) true = box27704_11_gram33_right := by decide +kernel

private def box27704_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram33_left.bind (run row27704Orientation.signs 16 0x804282418290924042a7a481a281a1b5b132ba819283b263b132428182302130))).map Grid.toRows)
private def box27704_11_gram34_run0 : Option (Grid 12) := box27704_11_gram34_run0Rows.map Grid.ofRows
private theorem box27704_11_gram34_run0_eq : (box27704_11_gram33_left.bind (run row27704Orientation.signs 16 0x804282418290924042a7a481a281a1b5b132ba819283b263b132428182302130)) = box27704_11_gram34_run0 := by decide +kernel

private theorem box27704_11_gram34_run : box27704_11_gram33_left.bind (run row27704Orientation.signs 16 0x804282418290924042a7a481a281a1b5b132ba819283b263b132428182302130) = box27704_11_gram34_run0 :=
  box27704_11_gram34_run0_eq

def box27704_11_gram34 : Tree 12 := .close 16 0x804282418290924042a7a481a281a1b5b132ba819283b263b132428182302130
private theorem box27704_11_gram34_checked : box27704_11_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram34_run (by decide +kernel)

private def box27704_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram33_right.bind (run row27704Orientation.signs 7 0xa490a081a1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_11_gram35_run0 : Option (Grid 12) := box27704_11_gram35_run0Rows.map Grid.ofRows
private theorem box27704_11_gram35_run0_eq : (box27704_11_gram33_right.bind (run row27704Orientation.signs 7 0xa490a081a1b5ba81b132b2632130)) = box27704_11_gram35_run0 := by decide +kernel

private theorem box27704_11_gram35_run : box27704_11_gram33_right.bind (run row27704Orientation.signs 7 0xa490a081a1b5ba81b132b2632130) = box27704_11_gram35_run0 :=
  box27704_11_gram35_run0_eq

private def box27704_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram35_run0 0 0 0 8 (85435659266182) false).map Grid.toRows)
private def box27704_11_gram35_left : Option (Grid 12) := box27704_11_gram35_leftRows.map Grid.ofRows
private theorem box27704_11_gram35_left_eq : splitChild? row27704Orientation.signs box27704_11_gram35_run0 0 0 0 8 (85435659266182) false = box27704_11_gram35_left := by decide +kernel

private def box27704_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram35_run0 0 0 0 8 (85435659266182) true).map Grid.toRows)
private def box27704_11_gram35_right : Option (Grid 12) := box27704_11_gram35_rightRows.map Grid.ofRows
private theorem box27704_11_gram35_right_eq : splitChild? row27704Orientation.signs box27704_11_gram35_run0 0 0 0 8 (85435659266182) true = box27704_11_gram35_right := by decide +kernel

private def box27704_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram35_left.bind (run row27704Orientation.signs 28 0x21a8a297a1b5a274a472ba329740a2747092a382a4724281a4908490a274928390837082a4729742a2814281a08140818741849082308130))).map Grid.toRows)
private def box27704_11_gram36_run0 : Option (Grid 12) := box27704_11_gram36_run0Rows.map Grid.ofRows
private theorem box27704_11_gram36_run0_eq : (box27704_11_gram35_left.bind (run row27704Orientation.signs 28 0x21a8a297a1b5a274a472ba329740a2747092a382a4724281a4908490a274928390837082a4729742a2814281a08140818741849082308130)) = box27704_11_gram36_run0 := by decide +kernel

private theorem box27704_11_gram36_run : box27704_11_gram35_left.bind (run row27704Orientation.signs 28 0x21a8a297a1b5a274a472ba329740a2747092a382a4724281a4908490a274928390837082a4729742a2814281a08140818741849082308130) = box27704_11_gram36_run0 :=
  box27704_11_gram36_run0_eq

def box27704_11_gram36 : Tree 12 := .close 28 0x21a8a297a1b5a274a472ba329740a2747092a382a4724281a4908490a274928390837082a4729742a2814281a08140818741849082308130
private theorem box27704_11_gram36_checked : box27704_11_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram36_run (by decide +kernel)

private def box27704_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram35_right.bind (run row27704Orientation.signs 25 0xa472a2814281a49084902180824042a7a274a082a47242814081a4908490a274a0839083a082a472a2814281408182308130))).map Grid.toRows)
private def box27704_11_gram37_run0 : Option (Grid 12) := box27704_11_gram37_run0Rows.map Grid.ofRows
private theorem box27704_11_gram37_run0_eq : (box27704_11_gram35_right.bind (run row27704Orientation.signs 25 0xa472a2814281a49084902180824042a7a274a082a47242814081a4908490a274a0839083a082a472a2814281408182308130)) = box27704_11_gram37_run0 := by decide +kernel

private theorem box27704_11_gram37_run : box27704_11_gram35_right.bind (run row27704Orientation.signs 25 0xa472a2814281a49084902180824042a7a274a082a47242814081a4908490a274a0839083a082a472a2814281408182308130) = box27704_11_gram37_run0 :=
  box27704_11_gram37_run0_eq

def box27704_11_gram37 : Tree 12 := .close 25 0xa472a2814281a49084902180824042a7a274a082a47242814081a4908490a274a0839083a082a472a2814281408182308130
private theorem box27704_11_gram37_checked : box27704_11_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram37_run (by decide +kernel)

def box27704_11_gram35 : Tree 12 := .split 7 0xa490a081a1b5ba81b132b2632130 0 8 (85435659266182) box27704_11_gram36 box27704_11_gram37
private theorem box27704_11_gram35_checked : box27704_11_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram35_run box27704_11_gram35_left_eq box27704_11_gram35_right_eq box27704_11_gram36_checked box27704_11_gram37_checked

def box27704_11_gram33 : Tree 12 := .split 12 0x849040818490b26340818490b29692839083408182308130 2 3 (73850986554486) box27704_11_gram34 box27704_11_gram35
private theorem box27704_11_gram33_checked : box27704_11_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram33_run box27704_11_gram33_left_eq box27704_11_gram33_right_eq box27704_11_gram34_checked box27704_11_gram35_checked

private def box27704_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram32_right.bind (run row27704Orientation.signs 6 0x4380b263b283a08382308130))).map Grid.toRows)
private def box27704_11_gram38_run0 : Option (Grid 12) := box27704_11_gram38_run0Rows.map Grid.ofRows
private theorem box27704_11_gram38_run0_eq : (box27704_11_gram32_right.bind (run row27704Orientation.signs 6 0x4380b263b283a08382308130)) = box27704_11_gram38_run0 := by decide +kernel

private theorem box27704_11_gram38_run : box27704_11_gram32_right.bind (run row27704Orientation.signs 6 0x4380b263b283a08382308130) = box27704_11_gram38_run0 :=
  box27704_11_gram38_run0_eq

private def box27704_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram38_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box27704_11_gram38_left : Option (Grid 12) := box27704_11_gram38_leftRows.map Grid.ofRows
private theorem box27704_11_gram38_left_eq : splitChild? row27704Orientation.signs box27704_11_gram38_run0 0 0 2 3 (73850986554486) false = box27704_11_gram38_left := by decide +kernel

private def box27704_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram38_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box27704_11_gram38_right : Option (Grid 12) := box27704_11_gram38_rightRows.map Grid.ofRows
private theorem box27704_11_gram38_right_eq : splitChild? row27704Orientation.signs box27704_11_gram38_run0 0 0 2 3 (73850986554486) true = box27704_11_gram38_right := by decide +kernel

private def box27704_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram38_left.bind (run row27704Orientation.signs 24 0x82a4a284a2748493a472a481a2818241432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_11_gram39_run0 : Option (Grid 12) := box27704_11_gram39_run0Rows.map Grid.ofRows
private theorem box27704_11_gram39_run0_eq : (box27704_11_gram38_left.bind (run row27704Orientation.signs 24 0x82a4a284a2748493a472a481a2818241432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130)) = box27704_11_gram39_run0 := by decide +kernel

private theorem box27704_11_gram39_run : box27704_11_gram38_left.bind (run row27704Orientation.signs 24 0x82a4a284a2748493a472a481a2818241432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130) = box27704_11_gram39_run0 :=
  box27704_11_gram39_run0_eq

def box27704_11_gram39 : Tree 12 := .close 24 0x82a4a284a2748493a472a481a2818241432142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_11_gram39_checked : box27704_11_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram39_run (by decide +kernel)

private def box27704_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram38_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_11_gram40_run0 : Option (Grid 12) := box27704_11_gram40_run0Rows.map Grid.ofRows
private theorem box27704_11_gram40_run0_eq : (box27704_11_gram38_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_11_gram40_run0 := by decide +kernel

private theorem box27704_11_gram40_run : box27704_11_gram38_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_11_gram40_run0 :=
  box27704_11_gram40_run0_eq

private def box27704_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram40_run0 0 0 0 8 (107760287403550) false).map Grid.toRows)
private def box27704_11_gram40_left : Option (Grid 12) := box27704_11_gram40_leftRows.map Grid.ofRows
private theorem box27704_11_gram40_left_eq : splitChild? row27704Orientation.signs box27704_11_gram40_run0 0 0 0 8 (107760287403550) false = box27704_11_gram40_left := by decide +kernel

private def box27704_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram40_run0 0 0 0 8 (107760287403550) true).map Grid.toRows)
private def box27704_11_gram40_right : Option (Grid 12) := box27704_11_gram40_rightRows.map Grid.ofRows
private theorem box27704_11_gram40_right_eq : splitChild? row27704Orientation.signs box27704_11_gram40_run0 0 0 0 8 (107760287403550) true = box27704_11_gram40_right := by decide +kernel

private def box27704_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram40_left.bind (run row27704Orientation.signs 14 0x924042a74081a490849092839083a082a28142814081a28082308130))).map Grid.toRows)
private def box27704_11_gram41_run0 : Option (Grid 12) := box27704_11_gram41_run0Rows.map Grid.ofRows
private theorem box27704_11_gram41_run0_eq : (box27704_11_gram40_left.bind (run row27704Orientation.signs 14 0x924042a74081a490849092839083a082a28142814081a28082308130)) = box27704_11_gram41_run0 := by decide +kernel

private theorem box27704_11_gram41_run : box27704_11_gram40_left.bind (run row27704Orientation.signs 14 0x924042a74081a490849092839083a082a28142814081a28082308130) = box27704_11_gram41_run0 :=
  box27704_11_gram41_run0_eq

def box27704_11_gram41 : Tree 12 := .close 14 0x924042a74081a490849092839083a082a28142814081a28082308130
private theorem box27704_11_gram41_checked : box27704_11_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram41_run (by decide +kernel)

private def box27704_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram40_right.bind (run row27704Orientation.signs 14 0x924042a7a2744281a4909283a0839083a082a2814081a28082308130))).map Grid.toRows)
private def box27704_11_gram42_run0 : Option (Grid 12) := box27704_11_gram42_run0Rows.map Grid.ofRows
private theorem box27704_11_gram42_run0_eq : (box27704_11_gram40_right.bind (run row27704Orientation.signs 14 0x924042a7a2744281a4909283a0839083a082a2814081a28082308130)) = box27704_11_gram42_run0 := by decide +kernel

private theorem box27704_11_gram42_run : box27704_11_gram40_right.bind (run row27704Orientation.signs 14 0x924042a7a2744281a4909283a0839083a082a2814081a28082308130) = box27704_11_gram42_run0 :=
  box27704_11_gram42_run0_eq

def box27704_11_gram42 : Tree 12 := .close 14 0x924042a7a2744281a4909283a0839083a082a2814081a28082308130
private theorem box27704_11_gram42_checked : box27704_11_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram42_run (by decide +kernel)

def box27704_11_gram40 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (107760287403550) box27704_11_gram41 box27704_11_gram42
private theorem box27704_11_gram40_checked : box27704_11_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram40_run box27704_11_gram40_left_eq box27704_11_gram40_right_eq box27704_11_gram41_checked box27704_11_gram42_checked

def box27704_11_gram38 : Tree 12 := .split 6 0x4380b263b283a08382308130 2 3 (73850986554486) box27704_11_gram39 box27704_11_gram40
private theorem box27704_11_gram38_checked : box27704_11_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram38_run box27704_11_gram38_left_eq box27704_11_gram38_right_eq box27704_11_gram39_checked box27704_11_gram40_checked

def box27704_11_gram32 : Tree 12 := .split 0 0x0 0 8 (96597973334866) box27704_11_gram33 box27704_11_gram38
private theorem box27704_11_gram32_checked : box27704_11_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram32_run box27704_11_gram32_left_eq box27704_11_gram32_right_eq box27704_11_gram33_checked box27704_11_gram38_checked

def box27704_11_gram22 : Tree 12 := .split 1 0xa083 2 3 (57732647838023) box27704_11_gram23 box27704_11_gram32
private theorem box27704_11_gram22_checked : box27704_11_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram22_run box27704_11_gram22_left_eq box27704_11_gram22_right_eq box27704_11_gram23_checked box27704_11_gram32_checked

def box27704_11_gram2 : Tree 12 := .split 0 0x0 0 8 (74273345197498) box27704_11_gram3 box27704_11_gram22
theorem box27704_11_gram2_checked : box27704_11_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram2_run box27704_11_gram2_left_eq box27704_11_gram2_right_eq box27704_11_gram3_checked box27704_11_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
