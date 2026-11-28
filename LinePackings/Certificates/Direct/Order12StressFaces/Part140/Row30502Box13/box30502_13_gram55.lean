module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13.Bounds

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram54_left.bind (run row30502Orientation.signs 31 0x8065809390839863905260526380632050869075806580939052605270325086329590757065859360525310508676928592539292303120907570652150))).map Grid.toRows)
private def box30502_13_gram55_run0 : Option (Grid 12) := box30502_13_gram55_run0Rows.map Grid.ofRows
private theorem box30502_13_gram55_run0_eq : (box30502_13_gram54_left.bind (run row30502Orientation.signs 31 0x8065809390839863905260526380632050869075806580939052605270325086329590757065859360525310508676928592539292303120907570652150)) = box30502_13_gram55_run0 := by decide +kernel

private theorem box30502_13_gram55_run : box30502_13_gram54_left.bind (run row30502Orientation.signs 31 0x8065809390839863905260526380632050869075806580939052605270325086329590757065859360525310508676928592539292303120907570652150) = box30502_13_gram55_run0 :=
  box30502_13_gram55_run0_eq

def box30502_13_gram55 : Tree 12 := .close 31 0x8065809390839863905260526380632050869075806580939052605270325086329590757065859360525310508676928592539292303120907570652150
theorem box30502_13_gram55_checked : box30502_13_gram55.checkToFrom row30502Orientation.signs (fun _ => false) box30502_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box30502_13_gram55_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
