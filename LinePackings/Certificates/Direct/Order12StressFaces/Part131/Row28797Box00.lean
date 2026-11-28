module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28797 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28797_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28797Pattern row28797Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box28797_0_start : Option (Grid 12) := box28797_0_startRows.map Grid.ofRows
private theorem box28797_0_start_eq : (some (angleStart row28797Pattern row28797Cuts (203787883138514, 205265626766245))) = box28797_0_start := by decide +kernel

private def box28797_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_0_start.bind (run row28797Orientation.signs 28 0x92614231219032109261219092612190926121909281926121909261219065b9968192816184928392739543548132812170714071303210))).map Grid.toRows)
private def box28797_0_gram0_run0 : Option (Grid 12) := box28797_0_gram0_run0Rows.map Grid.ofRows
private theorem box28797_0_gram0_run0_eq : (box28797_0_start.bind (run row28797Orientation.signs 28 0x92614231219032109261219092612190926121909281926121909261219065b9968192816184928392739543548132812170714071303210)) = box28797_0_gram0_run0 := by decide +kernel

private theorem box28797_0_gram0_run : box28797_0_start.bind (run row28797Orientation.signs 28 0x92614231219032109261219092612190926121909281926121909261219065b9968192816184928392739543548132812170714071303210) = box28797_0_gram0_run0 :=
  box28797_0_gram0_run0_eq

private def box28797_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_0_gram0_run0 0 0 2 4 (-99491565698650) false).map Grid.toRows)
private def box28797_0_gram0_left : Option (Grid 12) := box28797_0_gram0_leftRows.map Grid.ofRows
private theorem box28797_0_gram0_left_eq : splitChild? row28797Orientation.signs box28797_0_gram0_run0 0 0 2 4 (-99491565698650) false = box28797_0_gram0_left := by decide +kernel

private def box28797_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_0_gram0_run0 0 0 2 4 (-99491565698650) true).map Grid.toRows)
private def box28797_0_gram0_right : Option (Grid 12) := box28797_0_gram0_rightRows.map Grid.ofRows
private theorem box28797_0_gram0_right_eq : splitChild? row28797Orientation.signs box28797_0_gram0_run0 0 0 2 4 (-99491565698650) true = box28797_0_gram0_right := by decide +kernel

private theorem box28797_0_gram1_run : box28797_0_gram0_left.bind (run row28797Orientation.signs 0 0x0) = box28797_0_gram0_left :=
  run_from_zero row28797Orientation.signs 0 box28797_0_gram0_left

private def box28797_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_0_gram0_left 0 0 2 4 (-126248972269734) false).map Grid.toRows)
private def box28797_0_gram1_left : Option (Grid 12) := box28797_0_gram1_leftRows.map Grid.ofRows
private theorem box28797_0_gram1_left_eq : splitChild? row28797Orientation.signs box28797_0_gram0_left 0 0 2 4 (-126248972269734) false = box28797_0_gram1_left := by decide +kernel

private def box28797_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_0_gram0_left 0 0 2 4 (-126248972269734) true).map Grid.toRows)
private def box28797_0_gram1_right : Option (Grid 12) := box28797_0_gram1_rightRows.map Grid.ofRows
private theorem box28797_0_gram1_right_eq : splitChild? row28797Orientation.signs box28797_0_gram0_left 0 0 2 4 (-126248972269734) true = box28797_0_gram1_right := by decide +kernel

private def box28797_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_0_gram1_left.bind (run row28797Orientation.signs 17 0x96b565849543968154818621842165b995b696b56584618421849543814254818421))).map Grid.toRows)
private def box28797_0_gram2_run0 : Option (Grid 12) := box28797_0_gram2_run0Rows.map Grid.ofRows
private theorem box28797_0_gram2_run0_eq : (box28797_0_gram1_left.bind (run row28797Orientation.signs 17 0x96b565849543968154818621842165b995b696b56584618421849543814254818421)) = box28797_0_gram2_run0 := by decide +kernel

private theorem box28797_0_gram2_run : box28797_0_gram1_left.bind (run row28797Orientation.signs 17 0x96b565849543968154818621842165b995b696b56584618421849543814254818421) = box28797_0_gram2_run0 :=
  box28797_0_gram2_run0_eq

def box28797_0_gram2 : Tree 12 := .close 17 0x96b565849543968154818621842165b995b696b56584618421849543814254818421
private theorem box28797_0_gram2_checked : box28797_0_gram2.checkToFrom row28797Orientation.signs (fun _ => false) box28797_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box28797_0_gram2_run (by decide +kernel)

private def box28797_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_0_gram1_right.bind (run row28797Orientation.signs 12 0x61b5b19265819281b261b165658461747642926186212140))).map Grid.toRows)
private def box28797_0_gram3_run0 : Option (Grid 12) := box28797_0_gram3_run0Rows.map Grid.ofRows
private theorem box28797_0_gram3_run0_eq : (box28797_0_gram1_right.bind (run row28797Orientation.signs 12 0x61b5b19265819281b261b165658461747642926186212140)) = box28797_0_gram3_run0 := by decide +kernel

private theorem box28797_0_gram3_run : box28797_0_gram1_right.bind (run row28797Orientation.signs 12 0x61b5b19265819281b261b165658461747642926186212140) = box28797_0_gram3_run0 :=
  box28797_0_gram3_run0_eq

def box28797_0_gram3 : Tree 12 := .close 12 0x61b5b19265819281b261b165658461747642926186212140
private theorem box28797_0_gram3_checked : box28797_0_gram3.checkToFrom row28797Orientation.signs (fun _ => false) box28797_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box28797_0_gram3_run (by decide +kernel)

def box28797_0_gram1 : Tree 12 := .split 0 0x0 2 4 (-126248972269734) box28797_0_gram2 box28797_0_gram3
private theorem box28797_0_gram1_checked : box28797_0_gram1.checkToFrom row28797Orientation.signs (fun _ => false) box28797_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box28797_0_gram1_run box28797_0_gram1_left_eq box28797_0_gram1_right_eq box28797_0_gram2_checked box28797_0_gram3_checked

private def box28797_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_0_gram0_right.bind (run row28797Orientation.signs 21 0x96b5962195212190524065b995b696b56584618450849083804296819281528142319821862121909240))).map Grid.toRows)
private def box28797_0_gram4_run0 : Option (Grid 12) := box28797_0_gram4_run0Rows.map Grid.ofRows
private theorem box28797_0_gram4_run0_eq : (box28797_0_gram0_right.bind (run row28797Orientation.signs 21 0x96b5962195212190524065b995b696b56584618450849083804296819281528142319821862121909240)) = box28797_0_gram4_run0 := by decide +kernel

private theorem box28797_0_gram4_run : box28797_0_gram0_right.bind (run row28797Orientation.signs 21 0x96b5962195212190524065b995b696b56584618450849083804296819281528142319821862121909240) = box28797_0_gram4_run0 :=
  box28797_0_gram4_run0_eq

def box28797_0_gram4 : Tree 12 := .close 21 0x96b5962195212190524065b995b696b56584618450849083804296819281528142319821862121909240
private theorem box28797_0_gram4_checked : box28797_0_gram4.checkToFrom row28797Orientation.signs (fun _ => false) box28797_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box28797_0_gram4_run (by decide +kernel)

def box28797_0_gram0 : Tree 12 := .split 28 0x92614231219032109261219092612190926121909281926121909261219065b9968192816184928392739543548132812170714071303210 2 4 (-99491565698650) box28797_0_gram1 box28797_0_gram4
private theorem box28797_0_gram0_checked : box28797_0_gram0.checkToFrom row28797Orientation.signs (fun _ => false) box28797_0_start = true :=
  Tree.checkToFrom_split_eq box28797_0_gram0_run box28797_0_gram0_left_eq box28797_0_gram0_right_eq box28797_0_gram1_checked box28797_0_gram4_checked

def box28797_0 : CoherenceTree 12 := .box box28797_0_gram0

theorem box28797_0_checked : box28797_0.withAngles row28797Pattern row28797Orientation.signs row28797Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28797Pattern) (s := row28797Orientation.signs) (cuts := row28797Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box28797_0_gram0)
    box28797_0_start_eq box28797_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
