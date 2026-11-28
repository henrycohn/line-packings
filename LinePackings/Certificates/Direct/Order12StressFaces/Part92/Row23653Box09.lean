module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23653_9_start : Option (Grid 12) := box23653_9_startRows.map Grid.ofRows
private theorem box23653_9_start_eq : (some (angleStart row23653Pattern row23653Cuts (208959985835573, 209329421742506))) = box23653_9_start := by decide +kernel

private def box23653_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_start.bind (run row23653Orientation.signs 32 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a42153537150312130321065b794a773857185218597a4a17492648571537182718051502194602130321094a7738571852185817597a46042b78175818271735194602130))).map Grid.toRows)
private def box23653_9_gram0_run0 : Option (Grid 12) := box23653_9_gram0_run0Rows.map Grid.ofRows
private theorem box23653_9_gram0_run0_eq : (box23653_9_start.bind (run row23653Orientation.signs 32 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a42153537150312130321065b794a773857185218597a4a17492648571537182718051502194602130321094a7738571852185817597a46042b78175818271735194602130)) = box23653_9_gram0_run0 := by decide +kernel

private def box23653_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram0_run0.bind (run row23653Orientation.signs 22 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a421535371))).map Grid.toRows)
private def box23653_9_gram0_run32 : Option (Grid 12) := box23653_9_gram0_run32Rows.map Grid.ofRows
private theorem box23653_9_gram0_run32_eq : (box23653_9_gram0_run0.bind (run row23653Orientation.signs 22 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a421535371)) = box23653_9_gram0_run32 := by decide +kernel

private theorem box23653_9_gram0_run : box23653_9_start.bind (run row23653Orientation.signs 54 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a42153537150312130321065b794a773857185218597a4a17492648571537182718051502194602130321094a7738571852185817597a46042b78175818271735194602130) = box23653_9_gram0_run32 :=
  run_from_eq row23653Orientation.signs 32 22 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a42153537150312130321065b794a773857185218597a4a17492648571537182718051502194602130321094a7738571852185817597a46042b78175818271735194602130 box23653_9_gram0_run0_eq (box23653_9_gram0_run32_eq)

private def box23653_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_9_gram0_run32 0 0 3 4 (83542465660388) false).map Grid.toRows)
private def box23653_9_gram0_left : Option (Grid 12) := box23653_9_gram0_leftRows.map Grid.ofRows
private theorem box23653_9_gram0_left_eq : splitChild? row23653Orientation.signs box23653_9_gram0_run32 0 0 3 4 (83542465660388) false = box23653_9_gram0_left := by decide +kernel

private def box23653_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_9_gram0_run32 0 0 3 4 (83542465660388) true).map Grid.toRows)
private def box23653_9_gram0_right : Option (Grid 12) := box23653_9_gram0_rightRows.map Grid.ofRows
private theorem box23653_9_gram0_right_eq : splitChild? row23653Orientation.signs box23653_9_gram0_run32 0 0 3 4 (83542465660388) true = box23653_9_gram0_right := by decide +kernel

private def box23653_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram0_left.bind (run row23653Orientation.signs 17 0x94a797a494a797a494a797a494a797a494a797a494a797a494604051543150316510))).map Grid.toRows)
private def box23653_9_gram1_run0 : Option (Grid 12) := box23653_9_gram1_run0Rows.map Grid.ofRows
private theorem box23653_9_gram1_run0_eq : (box23653_9_gram0_left.bind (run row23653Orientation.signs 17 0x94a797a494a797a494a797a494a797a494a797a494a797a494604051543150316510)) = box23653_9_gram1_run0 := by decide +kernel

private theorem box23653_9_gram1_run : box23653_9_gram0_left.bind (run row23653Orientation.signs 17 0x94a797a494a797a494a797a494a797a494a797a494a797a494604051543150316510) = box23653_9_gram1_run0 :=
  box23653_9_gram1_run0_eq

private def box23653_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_9_gram1_run0 0 0 3 4 (58129992245531) false).map Grid.toRows)
private def box23653_9_gram1_left : Option (Grid 12) := box23653_9_gram1_leftRows.map Grid.ofRows
private theorem box23653_9_gram1_left_eq : splitChild? row23653Orientation.signs box23653_9_gram1_run0 0 0 3 4 (58129992245531) false = box23653_9_gram1_left := by decide +kernel

private def box23653_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_9_gram1_run0 0 0 3 4 (58129992245531) true).map Grid.toRows)
private def box23653_9_gram1_right : Option (Grid 12) := box23653_9_gram1_rightRows.map Grid.ofRows
private theorem box23653_9_gram1_right_eq : splitChild? row23653Orientation.signs box23653_9_gram1_run0 0 0 3 4 (58129992245531) true = box23653_9_gram1_right := by decide +kernel

private def box23653_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753954394a7957697a497537643954394a094606340957697a494a376437543a04360429571a0319460a3744253a14391436542405154316340))).map Grid.toRows)
private def box23653_9_gram2_run0 : Option (Grid 12) := box23653_9_gram2_run0Rows.map Grid.ofRows
private theorem box23653_9_gram2_run0_eq : (box23653_9_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753954394a7957697a497537643954394a094606340957697a494a376437543a04360429571a0319460a3744253a14391436542405154316340)) = box23653_9_gram2_run0 := by decide +kernel

private theorem box23653_9_gram2_run : box23653_9_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753954394a7957697a497537643954394a094606340957697a494a376437543a04360429571a0319460a3744253a14391436542405154316340) = box23653_9_gram2_run0 :=
  box23653_9_gram2_run0_eq

def box23653_9_gram2 : Tree 12 := .close 32 0x74a994a797a49753954394a7957697a497537643954394a094606340957697a494a376437543a04360429571a0319460a3744253a14391436542405154316340
private theorem box23653_9_gram2_checked : box23653_9_gram2.checkToFrom row23653Orientation.signs (fun _ => false) box23653_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box23653_9_gram2_run (by decide +kernel)

private def box23653_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram1_right.bind (run row23653Orientation.signs 32 0x94a797a497539543946094a7957697a497539543904360424051652094a75487957697a442739753764395436352946065403240843094a75487957697a465737643954363526342403132408430))).map Grid.toRows)
private def box23653_9_gram3_run0 : Option (Grid 12) := box23653_9_gram3_run0Rows.map Grid.ofRows
private theorem box23653_9_gram3_run0_eq : (box23653_9_gram1_right.bind (run row23653Orientation.signs 32 0x94a797a497539543946094a7957697a497539543904360424051652094a75487957697a442739753764395436352946065403240843094a75487957697a465737643954363526342403132408430)) = box23653_9_gram3_run0 := by decide +kernel

private def box23653_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram3_run0.bind (run row23653Orientation.signs 7 0x94a797a497539543946094a79576))).map Grid.toRows)
private def box23653_9_gram3_run32 : Option (Grid 12) := box23653_9_gram3_run32Rows.map Grid.ofRows
private theorem box23653_9_gram3_run32_eq : (box23653_9_gram3_run0.bind (run row23653Orientation.signs 7 0x94a797a497539543946094a79576)) = box23653_9_gram3_run32 := by decide +kernel

private theorem box23653_9_gram3_run : box23653_9_gram1_right.bind (run row23653Orientation.signs 39 0x94a797a497539543946094a7957697a497539543904360424051652094a75487957697a442739753764395436352946065403240843094a75487957697a465737643954363526342403132408430) = box23653_9_gram3_run32 :=
  run_from_eq row23653Orientation.signs 32 7 0x94a797a497539543946094a7957697a497539543904360424051652094a75487957697a442739753764395436352946065403240843094a75487957697a465737643954363526342403132408430 box23653_9_gram3_run0_eq (box23653_9_gram3_run32_eq)

def box23653_9_gram3 : Tree 12 := .close 39 0x94a797a497539543946094a7957697a497539543904360424051652094a75487957697a442739753764395436352946065403240843094a75487957697a465737643954363526342403132408430
private theorem box23653_9_gram3_checked : box23653_9_gram3.checkToFrom row23653Orientation.signs (fun _ => false) box23653_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box23653_9_gram3_run (by decide +kernel)

def box23653_9_gram1 : Tree 12 := .split 17 0x94a797a494a797a494a797a494a797a494a797a494a797a494604051543150316510 3 4 (58129992245531) box23653_9_gram2 box23653_9_gram3
private theorem box23653_9_gram1_checked : box23653_9_gram1.checkToFrom row23653Orientation.signs (fun _ => false) box23653_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23653_9_gram1_run box23653_9_gram1_left_eq box23653_9_gram1_right_eq box23653_9_gram2_checked box23653_9_gram3_checked

private def box23653_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram0_right.bind (run row23653Orientation.signs 32 0x97a49753945395437532324094a79576437697a473646573647342739753945376439543635254324031324094a79576437697a463746573427376434372635263425431403165103210))).map Grid.toRows)
private def box23653_9_gram4_run0 : Option (Grid 12) := box23653_9_gram4_run0Rows.map Grid.ofRows
private theorem box23653_9_gram4_run0_eq : (box23653_9_gram0_right.bind (run row23653Orientation.signs 32 0x97a49753945395437532324094a79576437697a473646573647342739753945376439543635254324031324094a79576437697a463746573427376434372635263425431403165103210)) = box23653_9_gram4_run0 := by decide +kernel

private def box23653_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_9_gram4_run0.bind (run row23653Orientation.signs 5 0x97a49753945395437532))).map Grid.toRows)
private def box23653_9_gram4_run32 : Option (Grid 12) := box23653_9_gram4_run32Rows.map Grid.ofRows
private theorem box23653_9_gram4_run32_eq : (box23653_9_gram4_run0.bind (run row23653Orientation.signs 5 0x97a49753945395437532)) = box23653_9_gram4_run32 := by decide +kernel

private theorem box23653_9_gram4_run : box23653_9_gram0_right.bind (run row23653Orientation.signs 37 0x97a49753945395437532324094a79576437697a473646573647342739753945376439543635254324031324094a79576437697a463746573427376434372635263425431403165103210) = box23653_9_gram4_run32 :=
  run_from_eq row23653Orientation.signs 32 5 0x97a49753945395437532324094a79576437697a473646573647342739753945376439543635254324031324094a79576437697a463746573427376434372635263425431403165103210 box23653_9_gram4_run0_eq (box23653_9_gram4_run32_eq)

def box23653_9_gram4 : Tree 12 := .close 37 0x97a49753945395437532324094a79576437697a473646573647342739753945376439543635254324031324094a79576437697a463746573427376434372635263425431403165103210
private theorem box23653_9_gram4_checked : box23653_9_gram4.checkToFrom row23653Orientation.signs (fun _ => false) box23653_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box23653_9_gram4_run (by decide +kernel)

def box23653_9_gram0 : Tree 12 := .split 54 0x61427581547153712130321094a7738597a42153805343729562615253712130321094a7738597a42153537150312130321065b794a773857185218597a4a17492648571537182718051502194602130321094a7738571852185817597a46042b78175818271735194602130 3 4 (83542465660388) box23653_9_gram1 box23653_9_gram4
private theorem box23653_9_gram0_checked : box23653_9_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_9_start = true :=
  Tree.checkToFrom_split_eq box23653_9_gram0_run box23653_9_gram0_left_eq box23653_9_gram0_right_eq box23653_9_gram1_checked box23653_9_gram4_checked

def box23653_9 : CoherenceTree 12 := .box box23653_9_gram0

theorem box23653_9_checked : box23653_9.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23653_9_gram0)
    box23653_9_start_eq box23653_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
