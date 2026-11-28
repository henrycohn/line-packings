module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23653_6_start : Option (Grid 12) := box23653_6_startRows.map Grid.ofRows
private theorem box23653_6_start_eq : (some (angleStart row23653Pattern row23653Cuts (207851678114774, 208221114021707))) = box23653_6_start := by decide +kernel

private def box23653_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_start.bind (run row23653Orientation.signs 32 0x95302130321094a797a421534372537150312130321094a7738597a4215353712130321094a7738597a42153537173855371502194602130321094a77385218597a460427351946021303210))).map Grid.toRows)
private def box23653_6_gram0_run0 : Option (Grid 12) := box23653_6_gram0_run0Rows.map Grid.ofRows
private theorem box23653_6_gram0_run0_eq : (box23653_6_start.bind (run row23653Orientation.signs 32 0x95302130321094a797a421534372537150312130321094a7738597a4215353712130321094a7738597a42153537173855371502194602130321094a77385218597a460427351946021303210)) = box23653_6_gram0_run0 := by decide +kernel

private def box23653_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_gram0_run0.bind (run row23653Orientation.signs 6 0x95302130321094a797a42153))).map Grid.toRows)
private def box23653_6_gram0_run32 : Option (Grid 12) := box23653_6_gram0_run32Rows.map Grid.ofRows
private theorem box23653_6_gram0_run32_eq : (box23653_6_gram0_run0.bind (run row23653Orientation.signs 6 0x95302130321094a797a42153)) = box23653_6_gram0_run32 := by decide +kernel

private theorem box23653_6_gram0_run : box23653_6_start.bind (run row23653Orientation.signs 38 0x95302130321094a797a421534372537150312130321094a7738597a4215353712130321094a7738597a42153537173855371502194602130321094a77385218597a460427351946021303210) = box23653_6_gram0_run32 :=
  run_from_eq row23653Orientation.signs 32 6 0x95302130321094a797a421534372537150312130321094a7738597a4215353712130321094a7738597a42153537173855371502194602130321094a77385218597a460427351946021303210 box23653_6_gram0_run0_eq (box23653_6_gram0_run32_eq)

private def box23653_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_6_gram0_run32 0 0 3 4 (93271064897901) false).map Grid.toRows)
private def box23653_6_gram0_left : Option (Grid 12) := box23653_6_gram0_leftRows.map Grid.ofRows
private theorem box23653_6_gram0_left_eq : splitChild? row23653Orientation.signs box23653_6_gram0_run32 0 0 3 4 (93271064897901) false = box23653_6_gram0_left := by decide +kernel

private def box23653_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_6_gram0_run32 0 0 3 4 (93271064897901) true).map Grid.toRows)
private def box23653_6_gram0_right : Option (Grid 12) := box23653_6_gram0_rightRows.map Grid.ofRows
private theorem box23653_6_gram0_right_eq : splitChild? row23653Orientation.signs box23653_6_gram0_run32 0 0 3 4 (93271064897901) true = box23653_6_gram0_right := by decide +kernel

private def box23653_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_gram0_left.bind (run row23653Orientation.signs 31 0x94a797a494a797a494a797a494a797a494a797a494a797a45432321094a797a42153405194607532543240512130321094a797a421535432543121303210))).map Grid.toRows)
private def box23653_6_gram1_run0 : Option (Grid 12) := box23653_6_gram1_run0Rows.map Grid.ofRows
private theorem box23653_6_gram1_run0_eq : (box23653_6_gram0_left.bind (run row23653Orientation.signs 31 0x94a797a494a797a494a797a494a797a494a797a494a797a45432321094a797a42153405194607532543240512130321094a797a421535432543121303210)) = box23653_6_gram1_run0 := by decide +kernel

private theorem box23653_6_gram1_run : box23653_6_gram0_left.bind (run row23653Orientation.signs 31 0x94a797a494a797a494a797a494a797a494a797a494a797a45432321094a797a42153405194607532543240512130321094a797a421535432543121303210) = box23653_6_gram1_run0 :=
  box23653_6_gram1_run0_eq

private def box23653_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_6_gram1_run0 0 0 3 4 (61447576910331) false).map Grid.toRows)
private def box23653_6_gram1_left : Option (Grid 12) := box23653_6_gram1_leftRows.map Grid.ofRows
private theorem box23653_6_gram1_left_eq : splitChild? row23653Orientation.signs box23653_6_gram1_run0 0 0 3 4 (61447576910331) false = box23653_6_gram1_left := by decide +kernel

private def box23653_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_6_gram1_run0 0 0 3 4 (61447576910331) true).map Grid.toRows)
private def box23653_6_gram1_right : Option (Grid 12) := box23653_6_gram1_rightRows.map Grid.ofRows
private theorem box23653_6_gram1_right_eq : splitChild? row23653Orientation.signs box23653_6_gram1_run0 0 0 3 4 (61447576910331) true = box23653_6_gram1_right := by decide +kernel

private def box23653_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_gram1_left.bind (run row23653Orientation.signs 32 0x90649043604240516490946094a7549797a4957397539543904394a7957697a49753954394a7957697a49753764395439460634094a7957697a497537643405194606340957697a47643954365425432405154316340))).map Grid.toRows)
private def box23653_6_gram2_run0 : Option (Grid 12) := box23653_6_gram2_run0Rows.map Grid.ofRows
private theorem box23653_6_gram2_run0_eq : (box23653_6_gram1_left.bind (run row23653Orientation.signs 32 0x90649043604240516490946094a7549797a4957397539543904394a7957697a49753954394a7957697a49753764395439460634094a7957697a497537643405194606340957697a47643954365425432405154316340)) = box23653_6_gram2_run0 := by decide +kernel

private def box23653_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_gram2_run0.bind (run row23653Orientation.signs 11 0x90649043604240516490946094a7549797a495739753))).map Grid.toRows)
private def box23653_6_gram2_run32 : Option (Grid 12) := box23653_6_gram2_run32Rows.map Grid.ofRows
private theorem box23653_6_gram2_run32_eq : (box23653_6_gram2_run0.bind (run row23653Orientation.signs 11 0x90649043604240516490946094a7549797a495739753)) = box23653_6_gram2_run32 := by decide +kernel

private theorem box23653_6_gram2_run : box23653_6_gram1_left.bind (run row23653Orientation.signs 43 0x90649043604240516490946094a7549797a4957397539543904394a7957697a49753954394a7957697a49753764395439460634094a7957697a497537643405194606340957697a47643954365425432405154316340) = box23653_6_gram2_run32 :=
  run_from_eq row23653Orientation.signs 32 11 0x90649043604240516490946094a7549797a4957397539543904394a7957697a49753954394a7957697a49753764395439460634094a7957697a497537643405194606340957697a47643954365425432405154316340 box23653_6_gram2_run0_eq (box23653_6_gram2_run32_eq)

def box23653_6_gram2 : Tree 12 := .close 43 0x90649043604240516490946094a7549797a4957397539543904394a7957697a49753954394a7957697a49753764395439460634094a7957697a497537643405194606340957697a47643954365425432405154316340
private theorem box23653_6_gram2_checked : box23653_6_gram2.checkToFrom row23653Orientation.signs (fun _ => false) box23653_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box23653_6_gram2_run (by decide +kernel)

private def box23653_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_gram1_right.bind (run row23653Orientation.signs 19 0x94a797a4975394a7957697a49573764395626352946032409543654392439043634254314031))).map Grid.toRows)
private def box23653_6_gram3_run0 : Option (Grid 12) := box23653_6_gram3_run0Rows.map Grid.ofRows
private theorem box23653_6_gram3_run0_eq : (box23653_6_gram1_right.bind (run row23653Orientation.signs 19 0x94a797a4975394a7957697a49573764395626352946032409543654392439043634254314031)) = box23653_6_gram3_run0 := by decide +kernel

private theorem box23653_6_gram3_run : box23653_6_gram1_right.bind (run row23653Orientation.signs 19 0x94a797a4975394a7957697a49573764395626352946032409543654392439043634254314031) = box23653_6_gram3_run0 :=
  box23653_6_gram3_run0_eq

def box23653_6_gram3 : Tree 12 := .close 19 0x94a797a4975394a7957697a49573764395626352946032409543654392439043634254314031
private theorem box23653_6_gram3_checked : box23653_6_gram3.checkToFrom row23653Orientation.signs (fun _ => false) box23653_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box23653_6_gram3_run (by decide +kernel)

def box23653_6_gram1 : Tree 12 := .split 31 0x94a797a494a797a494a797a494a797a494a797a494a797a45432321094a797a42153405194607532543240512130321094a797a421535432543121303210 3 4 (61447576910331) box23653_6_gram2 box23653_6_gram3
private theorem box23653_6_gram1_checked : box23653_6_gram1.checkToFrom row23653Orientation.signs (fun _ => false) box23653_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23653_6_gram1_run box23653_6_gram1_left_eq box23653_6_gram1_right_eq box23653_6_gram2_checked box23653_6_gram3_checked

private def box23653_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_6_gram0_right.bind (run row23653Orientation.signs 29 0xa49797a4975394539543753294a79576437697a473647643956263527532543194609240321065b794a797a454732153b7434372403121303210))).map Grid.toRows)
private def box23653_6_gram4_run0 : Option (Grid 12) := box23653_6_gram4_run0Rows.map Grid.ofRows
private theorem box23653_6_gram4_run0_eq : (box23653_6_gram0_right.bind (run row23653Orientation.signs 29 0xa49797a4975394539543753294a79576437697a473647643956263527532543194609240321065b794a797a454732153b7434372403121303210)) = box23653_6_gram4_run0 := by decide +kernel

private theorem box23653_6_gram4_run : box23653_6_gram0_right.bind (run row23653Orientation.signs 29 0xa49797a4975394539543753294a79576437697a473647643956263527532543194609240321065b794a797a454732153b7434372403121303210) = box23653_6_gram4_run0 :=
  box23653_6_gram4_run0_eq

def box23653_6_gram4 : Tree 12 := .close 29 0xa49797a4975394539543753294a79576437697a473647643956263527532543194609240321065b794a797a454732153b7434372403121303210
private theorem box23653_6_gram4_checked : box23653_6_gram4.checkToFrom row23653Orientation.signs (fun _ => false) box23653_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box23653_6_gram4_run (by decide +kernel)

def box23653_6_gram0 : Tree 12 := .split 38 0x95302130321094a797a421534372537150312130321094a7738597a4215353712130321094a7738597a42153537173855371502194602130321094a77385218597a460427351946021303210 3 4 (93271064897901) box23653_6_gram1 box23653_6_gram4
private theorem box23653_6_gram0_checked : box23653_6_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_6_start = true :=
  Tree.checkToFrom_split_eq box23653_6_gram0_run box23653_6_gram0_left_eq box23653_6_gram0_right_eq box23653_6_gram1_checked box23653_6_gram4_checked

def box23653_6 : CoherenceTree 12 := .box box23653_6_gram0

theorem box23653_6_checked : box23653_6.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23653_6_gram0)
    box23653_6_start_eq box23653_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
