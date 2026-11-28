module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11144 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11144_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11144Pattern row11144Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11144_12_start : Option (Grid 12) := box11144_12_startRows.map Grid.ofRows
private theorem box11144_12_start_eq : (some (angleStart row11144Pattern row11144Cuts (208221114021707, 208590549928640))) = box11144_12_start := by decide +kernel

private def box11144_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_12_start.bind (run row11144Orientation.signs 32 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b6402184b993b8b498b39884b9b49884b9b486))).map Grid.toRows)
private def box11144_12_gram0_run0 : Option (Grid 12) := box11144_12_gram0_run0Rows.map Grid.ofRows
private theorem box11144_12_gram0_run0_eq : (box11144_12_start.bind (run row11144Orientation.signs 32 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b6402184b993b8b498b39884b9b49884b9b486)) = box11144_12_gram0_run0 := by decide +kernel

private def box11144_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_12_gram0_run0.bind (run row11144Orientation.signs 32 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498))).map Grid.toRows)
private def box11144_12_gram0_run32 : Option (Grid 12) := box11144_12_gram0_run32Rows.map Grid.ofRows
private theorem box11144_12_gram0_run32_eq : (box11144_12_gram0_run0.bind (run row11144Orientation.signs 32 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498)) = box11144_12_gram0_run32 := by decide +kernel

private def box11144_12_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_12_gram0_run32.bind (run row11144Orientation.signs 6 0x84b993b8b398439885b79384))).map Grid.toRows)
private def box11144_12_gram0_run64 : Option (Grid 12) := box11144_12_gram0_run64Rows.map Grid.ofRows
private theorem box11144_12_gram0_run64_eq : (box11144_12_gram0_run32.bind (run row11144Orientation.signs 6 0x84b993b8b398439885b79384)) = box11144_12_gram0_run64 := by decide +kernel

private theorem box11144_12_gram0_run : box11144_12_start.bind (run row11144Orientation.signs 70 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b6402184b993b8b498b39884b9b49884b9b486) = box11144_12_gram0_run64 :=
  run_from_eq row11144Orientation.signs 32 38 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b6402184b993b8b498b39884b9b49884b9b486 box11144_12_gram0_run0_eq (run_from_eq row11144Orientation.signs 32 6 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498 box11144_12_gram0_run32_eq (box11144_12_gram0_run64_eq))

private def box11144_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_12_gram0_run64 0 0 2 8 (-22075721783424) false).map Grid.toRows)
private def box11144_12_gram0_left : Option (Grid 12) := box11144_12_gram0_leftRows.map Grid.ofRows
private theorem box11144_12_gram0_left_eq : splitChild? row11144Orientation.signs box11144_12_gram0_run64 0 0 2 8 (-22075721783424) false = box11144_12_gram0_left := by decide +kernel

private def box11144_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_12_gram0_run64 0 0 2 8 (-22075721783424) true).map Grid.toRows)
private def box11144_12_gram0_right : Option (Grid 12) := box11144_12_gram0_rightRows.map Grid.ofRows
private theorem box11144_12_gram0_right_eq : splitChild? row11144Orientation.signs box11144_12_gram0_run64 0 0 2 8 (-22075721783424) true = box11144_12_gram0_right := by decide +kernel

private def box11144_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_12_gram0_left.bind (run row11144Orientation.signs 30 0x4392934292412130321093b8b39892b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b4938487b3b483b243))).map Grid.toRows)
private def box11144_12_gram1_run0 : Option (Grid 12) := box11144_12_gram1_run0Rows.map Grid.ofRows
private theorem box11144_12_gram1_run0_eq : (box11144_12_gram0_left.bind (run row11144Orientation.signs 30 0x4392934292412130321093b8b39892b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b4938487b3b483b243)) = box11144_12_gram1_run0 := by decide +kernel

private theorem box11144_12_gram1_run : box11144_12_gram0_left.bind (run row11144Orientation.signs 30 0x4392934292412130321093b8b39892b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b4938487b3b483b243) = box11144_12_gram1_run0 :=
  box11144_12_gram1_run0_eq

def box11144_12_gram1 : Tree 12 := .close 30 0x4392934292412130321093b8b39892b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b4938487b3b483b243
private theorem box11144_12_gram1_checked : box11144_12_gram1.checkToFrom row11144Orientation.signs (fun _ => false) box11144_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box11144_12_gram1_run (by decide +kernel)

private def box11144_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_12_gram0_right.bind (run row11144Orientation.signs 17 0x2186218382438143817272b187617261824143212130b186b19432849184b4838143))).map Grid.toRows)
private def box11144_12_gram2_run0 : Option (Grid 12) := box11144_12_gram2_run0Rows.map Grid.ofRows
private theorem box11144_12_gram2_run0_eq : (box11144_12_gram0_right.bind (run row11144Orientation.signs 17 0x2186218382438143817272b187617261824143212130b186b19432849184b4838143)) = box11144_12_gram2_run0 := by decide +kernel

private theorem box11144_12_gram2_run : box11144_12_gram0_right.bind (run row11144Orientation.signs 17 0x2186218382438143817272b187617261824143212130b186b19432849184b4838143) = box11144_12_gram2_run0 :=
  box11144_12_gram2_run0_eq

def box11144_12_gram2 : Tree 12 := .close 17 0x2186218382438143817272b187617261824143212130b186b19432849184b4838143
private theorem box11144_12_gram2_checked : box11144_12_gram2.checkToFrom row11144Orientation.signs (fun _ => false) box11144_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11144_12_gram2_run (by decide +kernel)

def box11144_12_gram0 : Tree 12 := .split 70 0x84b993b8b398439885b79384b483876184b993b8b39843989384b4838173814384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b6402184b993b8b498b39884b9b49884b9b486 2 8 (-22075721783424) box11144_12_gram1 box11144_12_gram2
private theorem box11144_12_gram0_checked : box11144_12_gram0.checkToFrom row11144Orientation.signs (fun _ => false) box11144_12_start = true :=
  Tree.checkToFrom_split_eq box11144_12_gram0_run box11144_12_gram0_left_eq box11144_12_gram0_right_eq box11144_12_gram1_checked box11144_12_gram2_checked

def box11144_12 : CoherenceTree 12 := .box box11144_12_gram0

theorem box11144_12_checked : box11144_12.withAngles row11144Pattern row11144Orientation.signs row11144Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11144Pattern) (s := row11144Orientation.signs) (cuts := row11144Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11144_12_gram0)
    box11144_12_start_eq box11144_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
