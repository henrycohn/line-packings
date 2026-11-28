module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22837_0_start : Option (Grid 12) := box22837_0_startRows.map Grid.ofRows
private theorem box22837_0_start_eq : (some (angleStart row22837Pattern row22837Cuts (203787883138514, 205265626766245))) = box22837_0_start := by decide +kernel

private def box22837_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_0_start.bind (run row22837Orientation.signs 30 0x21303210b18421533210b4a8a67421535481b871b487b17571a47684a184b87185718640213032105487a187b1758694718486744381853164904390))).map Grid.toRows)
private def box22837_0_gram0_run0 : Option (Grid 12) := box22837_0_gram0_run0Rows.map Grid.ofRows
private theorem box22837_0_gram0_run0_eq : (box22837_0_start.bind (run row22837Orientation.signs 30 0x21303210b18421533210b4a8a67421535481b871b487b17571a47684a184b87185718640213032105487a187b1758694718486744381853164904390)) = box22837_0_gram0_run0 := by decide +kernel

private theorem box22837_0_gram0_run : box22837_0_start.bind (run row22837Orientation.signs 30 0x21303210b18421533210b4a8a67421535481b871b487b17571a47684a184b87185718640213032105487a187b1758694718486744381853164904390) = box22837_0_gram0_run0 :=
  box22837_0_gram0_run0_eq

private def box22837_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_0_gram0_run0 0 0 3 4 (110904977451709) false).map Grid.toRows)
private def box22837_0_gram0_left : Option (Grid 12) := box22837_0_gram0_leftRows.map Grid.ofRows
private theorem box22837_0_gram0_left_eq : splitChild? row22837Orientation.signs box22837_0_gram0_run0 0 0 3 4 (110904977451709) false = box22837_0_gram0_left := by decide +kernel

private def box22837_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_0_gram0_run0 0 0 3 4 (110904977451709) true).map Grid.toRows)
private def box22837_0_gram0_right : Option (Grid 12) := box22837_0_gram0_rightRows.map Grid.ofRows
private theorem box22837_0_gram0_right_eq : splitChild? row22837Orientation.signs box22837_0_gram0_run0 0 0 3 4 (110904977451709) true = box22837_0_gram0_right := by decide +kernel

private def box22837_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_0_gram0_left.bind (run row22837Orientation.signs 24 0x867486545483854376b14351654085ba65ba61ba5487a6b5b1757584658461848574619385439143a541854154316340))).map Grid.toRows)
private def box22837_0_gram1_run0 : Option (Grid 12) := box22837_0_gram1_run0Rows.map Grid.ofRows
private theorem box22837_0_gram1_run0_eq : (box22837_0_gram0_left.bind (run row22837Orientation.signs 24 0x867486545483854376b14351654085ba65ba61ba5487a6b5b1757584658461848574619385439143a541854154316340)) = box22837_0_gram1_run0 := by decide +kernel

private theorem box22837_0_gram1_run : box22837_0_gram0_left.bind (run row22837Orientation.signs 24 0x867486545483854376b14351654085ba65ba61ba5487a6b5b1757584658461848574619385439143a541854154316340) = box22837_0_gram1_run0 :=
  box22837_0_gram1_run0_eq

def box22837_0_gram1 : Tree 12 := .close 24 0x867486545483854376b14351654085ba65ba61ba5487a6b5b1757584658461848574619385439143a541854154316340
private theorem box22837_0_gram1_checked : box22837_0_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_0_gram1_run (by decide +kernel)

private def box22837_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_0_gram0_right.bind (run row22837Orientation.signs 26 0x76b17681864161b7b17661757684618461a28640654061baa67486742153548150216490321085ba2153a532a341403121303210))).map Grid.toRows)
private def box22837_0_gram2_run0 : Option (Grid 12) := box22837_0_gram2_run0Rows.map Grid.ofRows
private theorem box22837_0_gram2_run0_eq : (box22837_0_gram0_right.bind (run row22837Orientation.signs 26 0x76b17681864161b7b17661757684618461a28640654061baa67486742153548150216490321085ba2153a532a341403121303210)) = box22837_0_gram2_run0 := by decide +kernel

private theorem box22837_0_gram2_run : box22837_0_gram0_right.bind (run row22837Orientation.signs 26 0x76b17681864161b7b17661757684618461a28640654061baa67486742153548150216490321085ba2153a532a341403121303210) = box22837_0_gram2_run0 :=
  box22837_0_gram2_run0_eq

def box22837_0_gram2 : Tree 12 := .close 26 0x76b17681864161b7b17661757684618461a28640654061baa67486742153548150216490321085ba2153a532a341403121303210
private theorem box22837_0_gram2_checked : box22837_0_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box22837_0_gram2_run (by decide +kernel)

def box22837_0_gram0 : Tree 12 := .split 30 0x21303210b18421533210b4a8a67421535481b871b487b17571a47684a184b87185718640213032105487a187b1758694718486744381853164904390 3 4 (110904977451709) box22837_0_gram1 box22837_0_gram2
private theorem box22837_0_gram0_checked : box22837_0_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_0_start = true :=
  Tree.checkToFrom_split_eq box22837_0_gram0_run box22837_0_gram0_left_eq box22837_0_gram0_right_eq box22837_0_gram1_checked box22837_0_gram2_checked

def box22837_0 : CoherenceTree 12 := .box box22837_0_gram0

theorem box22837_0_checked : box22837_0.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22837_0_gram0)
    box22837_0_start_eq box22837_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
