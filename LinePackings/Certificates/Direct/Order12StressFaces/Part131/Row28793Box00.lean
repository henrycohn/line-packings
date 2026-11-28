module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28793 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28793_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28793Pattern row28793Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box28793_0_start : Option (Grid 12) := box28793_0_startRows.map Grid.ofRows
private theorem box28793_0_start_eq : (some (angleStart row28793Pattern row28793Cuts (203787883138514, 205265626766245))) = box28793_0_start := by decide +kernel

private def box28793_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_0_start.bind (run row28793Orientation.signs 32 0x90b5507470b2b792b09150919261b751b051b7902190951091b5b1955074b192b76295b1b691b0919261b0512190547075405410b19595735073547192619751219097406184976475a3509192817621217071407130))).map Grid.toRows)
private def box28793_0_gram0_run0 : Option (Grid 12) := box28793_0_gram0_run0Rows.map Grid.ofRows
private theorem box28793_0_gram0_run0_eq : (box28793_0_start.bind (run row28793Orientation.signs 32 0x90b5507470b2b792b09150919261b751b051b7902190951091b5b1955074b192b76295b1b691b0919261b0512190547075405410b19595735073547192619751219097406184976475a3509192817621217071407130)) = box28793_0_gram0_run0 := by decide +kernel

private def box28793_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28793_0_gram0_run0.bind (run row28793Orientation.signs 11 0x90b5507470b2b792b09150919261b751b051b7902190))).map Grid.toRows)
private def box28793_0_gram0_run32 : Option (Grid 12) := box28793_0_gram0_run32Rows.map Grid.ofRows
private theorem box28793_0_gram0_run32_eq : (box28793_0_gram0_run0.bind (run row28793Orientation.signs 11 0x90b5507470b2b792b09150919261b751b051b7902190)) = box28793_0_gram0_run32 := by decide +kernel

private theorem box28793_0_gram0_run : box28793_0_start.bind (run row28793Orientation.signs 43 0x90b5507470b2b792b09150919261b751b051b7902190951091b5b1955074b192b76295b1b691b0919261b0512190547075405410b19595735073547192619751219097406184976475a3509192817621217071407130) = box28793_0_gram0_run32 :=
  run_from_eq row28793Orientation.signs 32 11 0x90b5507470b2b792b09150919261b751b051b7902190951091b5b1955074b192b76295b1b691b0919261b0512190547075405410b19595735073547192619751219097406184976475a3509192817621217071407130 box28793_0_gram0_run0_eq (box28793_0_gram0_run32_eq)

def box28793_0_gram0 : Tree 12 := .close 43 0x90b5507470b2b792b09150919261b751b051b7902190951091b5b1955074b192b76295b1b691b0919261b0512190547075405410b19595735073547192619751219097406184976475a3509192817621217071407130
private theorem box28793_0_gram0_checked : box28793_0_gram0.checkToFrom row28793Orientation.signs (fun _ => false) box28793_0_start = true :=
  Tree.checkToFrom_close_eq box28793_0_gram0_run (by decide +kernel)

def box28793_0 : CoherenceTree 12 := .box box28793_0_gram0

theorem box28793_0_checked : box28793_0.withAngles row28793Pattern row28793Orientation.signs row28793Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28793Pattern) (s := row28793Orientation.signs) (cuts := row28793Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box28793_0_gram0)
    box28793_0_start_eq box28793_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
