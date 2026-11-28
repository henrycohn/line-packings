module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box12138_0_start : Option (Grid 12) := box12138_0_startRows.map Grid.ofRows
private theorem box12138_0_start_eq : (some (angleStart row12138Pattern row12138Cuts (203787883138514, 205265626766245))) = box12138_0_start := by decide +kernel

private def box12138_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_0_start.bind (run row12138Orientation.signs 32 0x746264527291427142312130431032104297219772b6b27665b29271403121303210219772b6b27621303210219772b642a6b276439192712130321064a7219772b6b27692b591742130))).map Grid.toRows)
private def box12138_0_gram0_run0 : Option (Grid 12) := box12138_0_gram0_run0Rows.map Grid.ofRows
private theorem box12138_0_gram0_run0_eq : (box12138_0_start.bind (run row12138Orientation.signs 32 0x746264527291427142312130431032104297219772b6b27665b29271403121303210219772b6b27621303210219772b642a6b276439192712130321064a7219772b6b27692b591742130)) = box12138_0_gram0_run0 := by decide +kernel

private def box12138_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_0_gram0_run0.bind (run row12138Orientation.signs 5 0x74626452729142714231))).map Grid.toRows)
private def box12138_0_gram0_run32 : Option (Grid 12) := box12138_0_gram0_run32Rows.map Grid.ofRows
private theorem box12138_0_gram0_run32_eq : (box12138_0_gram0_run0.bind (run row12138Orientation.signs 5 0x74626452729142714231)) = box12138_0_gram0_run32 := by decide +kernel

private theorem box12138_0_gram0_run : box12138_0_start.bind (run row12138Orientation.signs 37 0x746264527291427142312130431032104297219772b6b27665b29271403121303210219772b6b27621303210219772b642a6b276439192712130321064a7219772b6b27692b591742130) = box12138_0_gram0_run32 :=
  run_from_eq row12138Orientation.signs 32 5 0x746264527291427142312130431032104297219772b6b27665b29271403121303210219772b6b27621303210219772b642a6b276439192712130321064a7219772b6b27692b591742130 box12138_0_gram0_run0_eq (box12138_0_gram0_run32_eq)

def box12138_0_gram0 : Tree 12 := .close 37 0x746264527291427142312130431032104297219772b6b27665b29271403121303210219772b6b27621303210219772b642a6b276439192712130321064a7219772b6b27692b591742130
private theorem box12138_0_gram0_checked : box12138_0_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_0_start = true :=
  Tree.checkToFrom_close_eq box12138_0_gram0_run (by decide +kernel)

def box12138_0 : CoherenceTree 12 := .box box12138_0_gram0

theorem box12138_0_checked : box12138_0.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box12138_0_gram0)
    box12138_0_start_eq box12138_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
