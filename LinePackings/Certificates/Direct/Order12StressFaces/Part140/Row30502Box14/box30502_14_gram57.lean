module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds

/-! # Gram checks for row 30502 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram56_left.bind (run row30502Orientation.signs 32 0x9083806290526052983295328260532050863295809390526052532050863295907570658093769290526052703253205086329590757065859360529230531050869075706576928592539292303120907570652150))).map Grid.toRows)
private def box30502_14_gram57_run0 : Option (Grid 12) := box30502_14_gram57_run0Rows.map Grid.ofRows
private theorem box30502_14_gram57_run0_eq : (box30502_14_gram56_left.bind (run row30502Orientation.signs 32 0x9083806290526052983295328260532050863295809390526052532050863295907570658093769290526052703253205086329590757065859360529230531050869075706576928592539292303120907570652150)) = box30502_14_gram57_run0 := by decide +kernel

private def box30502_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram57_run0.bind (run row30502Orientation.signs 11 0x90838062905260529832953282605320508632958093))).map Grid.toRows)
private def box30502_14_gram57_run32 : Option (Grid 12) := box30502_14_gram57_run32Rows.map Grid.ofRows
private theorem box30502_14_gram57_run32_eq : (box30502_14_gram57_run0.bind (run row30502Orientation.signs 11 0x90838062905260529832953282605320508632958093)) = box30502_14_gram57_run32 := by decide +kernel

private theorem box30502_14_gram57_run : box30502_14_gram56_left.bind (run row30502Orientation.signs 43 0x9083806290526052983295328260532050863295809390526052532050863295907570658093769290526052703253205086329590757065859360529230531050869075706576928592539292303120907570652150) = box30502_14_gram57_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0x9083806290526052983295328260532050863295809390526052532050863295907570658093769290526052703253205086329590757065859360529230531050869075706576928592539292303120907570652150 box30502_14_gram57_run0_eq (box30502_14_gram57_run32_eq)

def box30502_14_gram57 : Tree 12 := .close 43 0x9083806290526052983295328260532050863295809390526052532050863295907570658093769290526052703253205086329590757065859360529230531050869075706576928592539292303120907570652150
theorem box30502_14_gram57_checked : box30502_14_gram57.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram57_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
