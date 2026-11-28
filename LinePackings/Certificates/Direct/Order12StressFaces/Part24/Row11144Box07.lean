module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11144 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11144_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11144Pattern row11144Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11144_7_start : Option (Grid 12) := box11144_7_startRows.map Grid.ofRows
private theorem box11144_7_start_eq : (some (angleStart row11144Pattern row11144Cuts (206373934487043, 206743370393976))) = box11144_7_start := by decide +kernel

private def box11144_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_7_start.bind (run row11144Orientation.signs 32 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b39843989384321084b993b8b498b3984398938484b993b8b498b39843989384214084b9b498439884b993b8b498b39884b993b8b398b486))).map Grid.toRows)
private def box11144_7_gram0_run0 : Option (Grid 12) := box11144_7_gram0_run0Rows.map Grid.ofRows
private theorem box11144_7_gram0_run0_eq : (box11144_7_start.bind (run row11144Orientation.signs 32 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b39843989384321084b993b8b498b3984398938484b993b8b498b39843989384214084b9b498439884b993b8b498b39884b993b8b398b486)) = box11144_7_gram0_run0 := by decide +kernel

private def box11144_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_7_gram0_run0.bind (run row11144Orientation.signs 32 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398))).map Grid.toRows)
private def box11144_7_gram0_run32 : Option (Grid 12) := box11144_7_gram0_run32Rows.map Grid.ofRows
private theorem box11144_7_gram0_run32_eq : (box11144_7_gram0_run0.bind (run row11144Orientation.signs 32 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398)) = box11144_7_gram0_run32 := by decide +kernel

private def box11144_7_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_7_gram0_run32.bind (run row11144Orientation.signs 3 0x321032942194))).map Grid.toRows)
private def box11144_7_gram0_run64 : Option (Grid 12) := box11144_7_gram0_run64Rows.map Grid.ofRows
private theorem box11144_7_gram0_run64_eq : (box11144_7_gram0_run32.bind (run row11144Orientation.signs 3 0x321032942194)) = box11144_7_gram0_run64 := by decide +kernel

private theorem box11144_7_gram0_run : box11144_7_start.bind (run row11144Orientation.signs 67 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b39843989384321084b993b8b498b3984398938484b993b8b498b39843989384214084b9b498439884b993b8b498b39884b993b8b398b486) = box11144_7_gram0_run64 :=
  run_from_eq row11144Orientation.signs 32 35 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b39843989384321084b993b8b498b3984398938484b993b8b498b39843989384214084b9b498439884b993b8b498b39884b993b8b398b486 box11144_7_gram0_run0_eq (run_from_eq row11144Orientation.signs 32 3 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398 box11144_7_gram0_run32_eq (box11144_7_gram0_run64_eq))

def box11144_7_gram0 : Tree 12 := .close 67 0x32103294219493429241213093b8b398439892b696b432b493849184b4838173b24384b993b8b3984398938487b3b48384b993b8b39843989384b48384b993b8b498b3984398938484b993b8b498b39843989384321084b993b8b498b3984398938484b993b8b498b39843989384214084b9b498439884b993b8b498b39884b993b8b398b486
private theorem box11144_7_gram0_checked : box11144_7_gram0.checkToFrom row11144Orientation.signs (fun _ => false) box11144_7_start = true :=
  Tree.checkToFrom_close_eq box11144_7_gram0_run (by decide +kernel)

def box11144_7 : CoherenceTree 12 := .box box11144_7_gram0

theorem box11144_7_checked : box11144_7.withAngles row11144Pattern row11144Orientation.signs row11144Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11144Pattern) (s := row11144Orientation.signs) (cuts := row11144Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11144_7_gram0)
    box11144_7_start_eq box11144_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
