module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11144 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11144_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11144Pattern row11144Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11144_14_start : Option (Grid 12) := box11144_14_startRows.map Grid.ofRows
private theorem box11144_14_start_eq : (some (angleStart row11144Pattern row11144Cuts (208959985835573, 209329421742506))) = box11144_14_start := by decide +kernel

private def box11144_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_14_start.bind (run row11144Orientation.signs 32 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b39884b9b4984021214084b985b7b486))).map Grid.toRows)
private def box11144_14_gram0_run0 : Option (Grid 12) := box11144_14_gram0_run0Rows.map Grid.ofRows
private theorem box11144_14_gram0_run0_eq : (box11144_14_start.bind (run row11144Orientation.signs 32 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b39884b9b4984021214084b985b7b486)) = box11144_14_gram0_run0 := by decide +kernel

private def box11144_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_14_gram0_run0.bind (run row11144Orientation.signs 32 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398))).map Grid.toRows)
private def box11144_14_gram0_run32 : Option (Grid 12) := box11144_14_gram0_run32Rows.map Grid.ofRows
private theorem box11144_14_gram0_run32_eq : (box11144_14_gram0_run0.bind (run row11144Orientation.signs 32 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398)) = box11144_14_gram0_run32 := by decide +kernel

private def box11144_14_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_14_gram0_run32.bind (run row11144Orientation.signs 4 0x84b993b8b3984398))).map Grid.toRows)
private def box11144_14_gram0_run64 : Option (Grid 12) := box11144_14_gram0_run64Rows.map Grid.ofRows
private theorem box11144_14_gram0_run64_eq : (box11144_14_gram0_run32.bind (run row11144Orientation.signs 4 0x84b993b8b3984398)) = box11144_14_gram0_run64 := by decide +kernel

private theorem box11144_14_gram0_run : box11144_14_start.bind (run row11144Orientation.signs 68 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b39884b9b4984021214084b985b7b486) = box11144_14_gram0_run64 :=
  run_from_eq row11144Orientation.signs 32 36 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b39884b9b4984021214084b985b7b486 box11144_14_gram0_run0_eq (run_from_eq row11144Orientation.signs 32 4 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398 box11144_14_gram0_run32_eq (box11144_14_gram0_run64_eq))

private def box11144_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_14_gram0_run64 0 0 2 8 (-21482237761026) false).map Grid.toRows)
private def box11144_14_gram0_left : Option (Grid 12) := box11144_14_gram0_leftRows.map Grid.ofRows
private theorem box11144_14_gram0_left_eq : splitChild? row11144Orientation.signs box11144_14_gram0_run64 0 0 2 8 (-21482237761026) false = box11144_14_gram0_left := by decide +kernel

private def box11144_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_14_gram0_run64 0 0 2 8 (-21482237761026) true).map Grid.toRows)
private def box11144_14_gram0_right : Option (Grid 12) := box11144_14_gram0_rightRows.map Grid.ofRows
private theorem box11144_14_gram0_right_eq : splitChild? row11144Orientation.signs box11144_14_gram0_run64 0 0 2 8 (-21482237761026) true = box11144_14_gram0_right := by decide +kernel

private def box11144_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_14_gram0_left.bind (run row11144Orientation.signs 32 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b49384b28487b3b483b24384b993b8b398439882b59384b483b24384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b483))).map Grid.toRows)
private def box11144_14_gram1_run0 : Option (Grid 12) := box11144_14_gram1_run0Rows.map Grid.ofRows
private theorem box11144_14_gram1_run0_eq : (box11144_14_gram0_left.bind (run row11144Orientation.signs 32 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b49384b28487b3b483b24384b993b8b398439882b59384b483b24384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b483)) = box11144_14_gram1_run0 := by decide +kernel

private def box11144_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_14_gram1_run0.bind (run row11144Orientation.signs 21 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b5))).map Grid.toRows)
private def box11144_14_gram1_run32 : Option (Grid 12) := box11144_14_gram1_run32Rows.map Grid.ofRows
private theorem box11144_14_gram1_run32_eq : (box11144_14_gram1_run0.bind (run row11144Orientation.signs 21 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b5)) = box11144_14_gram1_run32 := by decide +kernel

private theorem box11144_14_gram1_run : box11144_14_gram0_left.bind (run row11144Orientation.signs 53 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b49384b28487b3b483b24384b993b8b398439882b59384b483b24384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b483) = box11144_14_gram1_run32 :=
  run_from_eq row11144Orientation.signs 32 21 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b49384b28487b3b483b24384b993b8b398439882b59384b483b24384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b483 box11144_14_gram1_run0_eq (box11144_14_gram1_run32_eq)

def box11144_14_gram1 : Tree 12 := .close 53 0x92412130321092b621b6b18696b43294b1949384b2849184b483817384b993b8b398439892b6928682b596b49384b28487b3b483b24384b993b8b398439882b59384b483b24384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b483
private theorem box11144_14_gram1_checked : box11144_14_gram1.checkToFrom row11144Orientation.signs (fun _ => false) box11144_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box11144_14_gram1_run (by decide +kernel)

private def box11144_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_14_gram0_right.bind (run row11144Orientation.signs 17 0x312021b6b186b1943284b4838142b2717261432121304398b186b194328491848173))).map Grid.toRows)
private def box11144_14_gram2_run0 : Option (Grid 12) := box11144_14_gram2_run0Rows.map Grid.ofRows
private theorem box11144_14_gram2_run0_eq : (box11144_14_gram0_right.bind (run row11144Orientation.signs 17 0x312021b6b186b1943284b4838142b2717261432121304398b186b194328491848173)) = box11144_14_gram2_run0 := by decide +kernel

private theorem box11144_14_gram2_run : box11144_14_gram0_right.bind (run row11144Orientation.signs 17 0x312021b6b186b1943284b4838142b2717261432121304398b186b194328491848173) = box11144_14_gram2_run0 :=
  box11144_14_gram2_run0_eq

def box11144_14_gram2 : Tree 12 := .close 17 0x312021b6b186b1943284b4838142b2717261432121304398b186b194328491848173
private theorem box11144_14_gram2_checked : box11144_14_gram2.checkToFrom row11144Orientation.signs (fun _ => false) box11144_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box11144_14_gram2_run (by decide +kernel)

def box11144_14_gram0 : Tree 12 := .split 68 0x84b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b39884b9b4984021214084b985b7b486 2 8 (-21482237761026) box11144_14_gram1 box11144_14_gram2
private theorem box11144_14_gram0_checked : box11144_14_gram0.checkToFrom row11144Orientation.signs (fun _ => false) box11144_14_start = true :=
  Tree.checkToFrom_split_eq box11144_14_gram0_run box11144_14_gram0_left_eq box11144_14_gram0_right_eq box11144_14_gram1_checked box11144_14_gram2_checked

def box11144_14 : CoherenceTree 12 := .box box11144_14_gram0

theorem box11144_14_checked : box11144_14.withAngles row11144Pattern row11144Orientation.signs row11144Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11144Pattern) (s := row11144Orientation.signs) (cuts := row11144Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11144_14_gram0)
    box11144_14_start_eq box11144_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
