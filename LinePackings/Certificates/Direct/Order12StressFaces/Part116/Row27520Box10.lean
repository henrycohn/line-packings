module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27520 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27520_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27520Pattern row27520Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box27520_10_start : Option (Grid 12) := box27520_10_startRows.map Grid.ofRows
private theorem box27520_10_start_eq : (some (angleStart row27520Pattern row27520Cuts (208959985835573, 209698857649439))) = box27520_10_start := by decide +kernel

private def box27520_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_10_start.bind (run row27520Orientation.signs 32 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a7646072706276a184a1a041a031403143a8a395439571a461a46094a784a384a184718486a184a1a781a4815481439596a485a481a471a4a18484a1a48154818641))).map Grid.toRows)
private def box27520_10_gram0_run0 : Option (Grid 12) := box27520_10_gram0_run0Rows.map Grid.ofRows
private theorem box27520_10_gram0_run0_eq : (box27520_10_start.bind (run row27520Orientation.signs 32 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a7646072706276a184a1a041a031403143a8a395439571a461a46094a784a384a184718486a184a1a781a4815481439596a485a481a471a4a18484a1a48154818641)) = box27520_10_gram0_run0 := by decide +kernel

private def box27520_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_10_gram0_run0.bind (run row27520Orientation.signs 23 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a764))).map Grid.toRows)
private def box27520_10_gram0_run32 : Option (Grid 12) := box27520_10_gram0_run32Rows.map Grid.ofRows
private theorem box27520_10_gram0_run32_eq : (box27520_10_gram0_run0.bind (run row27520Orientation.signs 23 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a764)) = box27520_10_gram0_run32 := by decide +kernel

private theorem box27520_10_gram0_run : box27520_10_start.bind (run row27520Orientation.signs 55 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a7646072706276a184a1a041a031403143a8a395439571a461a46094a784a384a184718486a184a1a781a4815481439596a485a481a471a4a18484a1a48154818641) = box27520_10_gram0_run32 :=
  run_from_eq row27520Orientation.signs 32 23 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a7646072706276a184a1a041a031403143a8a395439571a461a46094a784a384a184718486a184a1a781a4815481439596a485a481a471a4a18484a1a48154818641 box27520_10_gram0_run0_eq (box27520_10_gram0_run32_eq)

def box27520_10_gram0 : Tree 12 := .close 55 0x8142428182612130321042a686a48674a27432702160a28742766072706276a1a481827181a471a460a4a784a7646072706276a184a1a041a031403143a8a395439571a461a46094a784a384a184718486a184a1a781a4815481439596a485a481a471a4a18484a1a48154818641
private theorem box27520_10_gram0_checked : box27520_10_gram0.checkToFrom row27520Orientation.signs (fun _ => false) box27520_10_start = true :=
  Tree.checkToFrom_close_eq box27520_10_gram0_run (by decide +kernel)

def box27520_10 : CoherenceTree 12 := .box box27520_10_gram0

theorem box27520_10_checked : box27520_10.withAngles row27520Pattern row27520Orientation.signs row27520Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27520Pattern) (s := row27520Orientation.signs) (cuts := row27520Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box27520_10_gram0)
    box27520_10_start_eq box27520_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
