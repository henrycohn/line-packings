module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23653_7_start : Option (Grid 12) := box23653_7_startRows.map Grid.ofRows
private theorem box23653_7_start_eq : (some (angleStart row23653Pattern row23653Cuts (208221114021707, 208590549928640))) = box23653_7_start := by decide +kernel

private def box23653_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_start.bind (run row23653Orientation.signs 32 0x94a7738597a421534372615261425371503195302130321094a7738597a42153537150312130321094a7738597a42153547153712130321094a77385718597a42153926485715371502194602130321065b773857185218560425371735121303210))).map Grid.toRows)
private def box23653_7_gram0_run0 : Option (Grid 12) := box23653_7_gram0_run0Rows.map Grid.ofRows
private theorem box23653_7_gram0_run0_eq : (box23653_7_start.bind (run row23653Orientation.signs 32 0x94a7738597a421534372615261425371503195302130321094a7738597a42153537150312130321094a7738597a42153547153712130321094a77385718597a42153926485715371502194602130321065b773857185218560425371735121303210)) = box23653_7_gram0_run0 := by decide +kernel

private def box23653_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram0_run0.bind (run row23653Orientation.signs 17 0x94a7738597a421534372615261425371503195302130321094a7738597a421535371))).map Grid.toRows)
private def box23653_7_gram0_run32 : Option (Grid 12) := box23653_7_gram0_run32Rows.map Grid.ofRows
private theorem box23653_7_gram0_run32_eq : (box23653_7_gram0_run0.bind (run row23653Orientation.signs 17 0x94a7738597a421534372615261425371503195302130321094a7738597a421535371)) = box23653_7_gram0_run32 := by decide +kernel

private theorem box23653_7_gram0_run : box23653_7_start.bind (run row23653Orientation.signs 49 0x94a7738597a421534372615261425371503195302130321094a7738597a42153537150312130321094a7738597a42153547153712130321094a77385718597a42153926485715371502194602130321065b773857185218560425371735121303210) = box23653_7_gram0_run32 :=
  run_from_eq row23653Orientation.signs 32 17 0x94a7738597a421534372615261425371503195302130321094a7738597a42153537150312130321094a7738597a42153547153712130321094a77385718597a42153926485715371502194602130321065b773857185218560425371735121303210 box23653_7_gram0_run0_eq (box23653_7_gram0_run32_eq)

private def box23653_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_7_gram0_run32 0 0 3 4 (90431896551733) false).map Grid.toRows)
private def box23653_7_gram0_left : Option (Grid 12) := box23653_7_gram0_leftRows.map Grid.ofRows
private theorem box23653_7_gram0_left_eq : splitChild? row23653Orientation.signs box23653_7_gram0_run32 0 0 3 4 (90431896551733) false = box23653_7_gram0_left := by decide +kernel

private def box23653_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_7_gram0_run32 0 0 3 4 (90431896551733) true).map Grid.toRows)
private def box23653_7_gram0_right : Option (Grid 12) := box23653_7_gram0_rightRows.map Grid.ofRows
private theorem box23653_7_gram0_right_eq : splitChild? row23653Orientation.signs box23653_7_gram0_run32 0 0 3 4 (90431896551733) true = box23653_7_gram0_right := by decide +kernel

private def box23653_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram0_left.bind (run row23653Orientation.signs 32 0x94a797a494a797a494a797a494a797a494a797a494a797a4321094a797a4215375322130321094a797a421532130321094a797a4215321303210215394604051543121303210))).map Grid.toRows)
private def box23653_7_gram1_run0 : Option (Grid 12) := box23653_7_gram1_run0Rows.map Grid.ofRows
private theorem box23653_7_gram1_run0_eq : (box23653_7_gram0_left.bind (run row23653Orientation.signs 32 0x94a797a494a797a494a797a494a797a494a797a494a797a4321094a797a4215375322130321094a797a421532130321094a797a4215321303210215394604051543121303210)) = box23653_7_gram1_run0 := by decide +kernel

private def box23653_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram1_run0.bind (run row23653Orientation.signs 3 0x94a797a494a7))).map Grid.toRows)
private def box23653_7_gram1_run32 : Option (Grid 12) := box23653_7_gram1_run32Rows.map Grid.ofRows
private theorem box23653_7_gram1_run32_eq : (box23653_7_gram1_run0.bind (run row23653Orientation.signs 3 0x94a797a494a7)) = box23653_7_gram1_run32 := by decide +kernel

private theorem box23653_7_gram1_run : box23653_7_gram0_left.bind (run row23653Orientation.signs 35 0x94a797a494a797a494a797a494a797a494a797a494a797a4321094a797a4215375322130321094a797a421532130321094a797a4215321303210215394604051543121303210) = box23653_7_gram1_run32 :=
  run_from_eq row23653Orientation.signs 32 3 0x94a797a494a797a494a797a494a797a494a797a494a797a4321094a797a4215375322130321094a797a421532130321094a797a4215321303210215394604051543121303210 box23653_7_gram1_run0_eq (box23653_7_gram1_run32_eq)

private def box23653_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_7_gram1_run32 0 0 3 4 (60542257028750) false).map Grid.toRows)
private def box23653_7_gram1_left : Option (Grid 12) := box23653_7_gram1_leftRows.map Grid.ofRows
private theorem box23653_7_gram1_left_eq : splitChild? row23653Orientation.signs box23653_7_gram1_run32 0 0 3 4 (60542257028750) false = box23653_7_gram1_left := by decide +kernel

private def box23653_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_7_gram1_run32 0 0 3 4 (60542257028750) true).map Grid.toRows)
private def box23653_7_gram1_right : Option (Grid 12) := box23653_7_gram1_rightRows.map Grid.ofRows
private theorem box23653_7_gram1_right_eq : splitChild? row23653Orientation.signs box23653_7_gram1_run32 0 0 3 4 (60542257028750) true = box23653_7_gram1_right := by decide +kernel

private def box23653_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753764395439460634094a7957697a47643954340519460634094a797a4604254324051946094a797a442536542543240515431))).map Grid.toRows)
private def box23653_7_gram2_run0 : Option (Grid 12) := box23653_7_gram2_run0Rows.map Grid.ofRows
private theorem box23653_7_gram2_run0_eq : (box23653_7_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753764395439460634094a7957697a47643954340519460634094a797a4604254324051946094a797a442536542543240515431)) = box23653_7_gram2_run0 := by decide +kernel

private def box23653_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram2_run0.bind (run row23653Orientation.signs 17 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a79576))).map Grid.toRows)
private def box23653_7_gram2_run32 : Option (Grid 12) := box23653_7_gram2_run32Rows.map Grid.ofRows
private theorem box23653_7_gram2_run32_eq : (box23653_7_gram2_run0.bind (run row23653Orientation.signs 17 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a79576)) = box23653_7_gram2_run32 := by decide +kernel

private theorem box23653_7_gram2_run : box23653_7_gram1_left.bind (run row23653Orientation.signs 49 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753764395439460634094a7957697a47643954340519460634094a797a4604254324051946094a797a442536542543240515431) = box23653_7_gram2_run32 :=
  run_from_eq row23653Orientation.signs 32 17 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753764395439460634094a7957697a47643954340519460634094a797a4604254324051946094a797a442536542543240515431 box23653_7_gram2_run0_eq (box23653_7_gram2_run32_eq)

def box23653_7_gram2 : Tree 12 := .close 49 0x74a994a797a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753954394a7957697a49753764395439460634094a7957697a47643954340519460634094a797a4604254324051946094a797a442536542543240515431
private theorem box23653_7_gram2_checked : box23653_7_gram2.checkToFrom row23653Orientation.signs (fun _ => false) box23653_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box23653_7_gram2_run (by decide +kernel)

private def box23653_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram1_right.bind (run row23653Orientation.signs 19 0x74a994a797a49753954394a7957697a476436543956294606540634092405487904340318430))).map Grid.toRows)
private def box23653_7_gram3_run0 : Option (Grid 12) := box23653_7_gram3_run0Rows.map Grid.ofRows
private theorem box23653_7_gram3_run0_eq : (box23653_7_gram1_right.bind (run row23653Orientation.signs 19 0x74a994a797a49753954394a7957697a476436543956294606540634092405487904340318430)) = box23653_7_gram3_run0 := by decide +kernel

private theorem box23653_7_gram3_run : box23653_7_gram1_right.bind (run row23653Orientation.signs 19 0x74a994a797a49753954394a7957697a476436543956294606540634092405487904340318430) = box23653_7_gram3_run0 :=
  box23653_7_gram3_run0_eq

def box23653_7_gram3 : Tree 12 := .close 19 0x74a994a797a49753954394a7957697a476436543956294606540634092405487904340318430
private theorem box23653_7_gram3_checked : box23653_7_gram3.checkToFrom row23653Orientation.signs (fun _ => false) box23653_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box23653_7_gram3_run (by decide +kernel)

def box23653_7_gram1 : Tree 12 := .split 35 0x94a797a494a797a494a797a494a797a494a797a494a797a4321094a797a4215375322130321094a797a421532130321094a797a4215321303210215394604051543121303210 3 4 (60542257028750) box23653_7_gram2 box23653_7_gram3
private theorem box23653_7_gram1_checked : box23653_7_gram1.checkToFrom row23653Orientation.signs (fun _ => false) box23653_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23653_7_gram1_run box23653_7_gram1_left_eq box23653_7_gram1_right_eq box23653_7_gram2_checked box23653_7_gram3_checked

private def box23653_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_7_gram0_right.bind (run row23653Orientation.signs 22 0x74a994a797a49753945395409576437697a4736454b365737643437295626352634275325431403165103210))).map Grid.toRows)
private def box23653_7_gram4_run0 : Option (Grid 12) := box23653_7_gram4_run0Rows.map Grid.ofRows
private theorem box23653_7_gram4_run0_eq : (box23653_7_gram0_right.bind (run row23653Orientation.signs 22 0x74a994a797a49753945395409576437697a4736454b365737643437295626352634275325431403165103210)) = box23653_7_gram4_run0 := by decide +kernel

private theorem box23653_7_gram4_run : box23653_7_gram0_right.bind (run row23653Orientation.signs 22 0x74a994a797a49753945395409576437697a4736454b365737643437295626352634275325431403165103210) = box23653_7_gram4_run0 :=
  box23653_7_gram4_run0_eq

def box23653_7_gram4 : Tree 12 := .close 22 0x74a994a797a49753945395409576437697a4736454b365737643437295626352634275325431403165103210
private theorem box23653_7_gram4_checked : box23653_7_gram4.checkToFrom row23653Orientation.signs (fun _ => false) box23653_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box23653_7_gram4_run (by decide +kernel)

def box23653_7_gram0 : Tree 12 := .split 49 0x94a7738597a421534372615261425371503195302130321094a7738597a42153537150312130321094a7738597a42153547153712130321094a77385718597a42153926485715371502194602130321065b773857185218560425371735121303210 3 4 (90431896551733) box23653_7_gram1 box23653_7_gram4
private theorem box23653_7_gram0_checked : box23653_7_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_7_start = true :=
  Tree.checkToFrom_split_eq box23653_7_gram0_run box23653_7_gram0_left_eq box23653_7_gram0_right_eq box23653_7_gram1_checked box23653_7_gram4_checked

def box23653_7 : CoherenceTree 12 := .box box23653_7_gram0

theorem box23653_7_checked : box23653_7.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23653_7_gram0)
    box23653_7_start_eq box23653_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
