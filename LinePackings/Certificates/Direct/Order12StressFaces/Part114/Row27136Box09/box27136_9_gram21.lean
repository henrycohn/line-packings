module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

/-! # Gram checks for row 27136 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram20_left.bind (run row27136Orientation.signs 32 0xa29792a6a296a974a274a6b34271423174906370734063a9a69763946094a9747692607292712190327097407430713064974297719470949374907474837043))).map Grid.toRows)
private def box27136_9_gram21_run0 : Option (Grid 12) := box27136_9_gram21_run0Rows.map Grid.ofRows
private theorem box27136_9_gram21_run0_eq : (box27136_9_gram20_left.bind (run row27136Orientation.signs 32 0xa29792a6a296a974a274a6b34271423174906370734063a9a69763946094a9747692607292712190327097407430713064974297719470949374907474837043)) = box27136_9_gram21_run0 := by decide +kernel

private theorem box27136_9_gram21_run : box27136_9_gram20_left.bind (run row27136Orientation.signs 32 0xa29792a6a296a974a274a6b34271423174906370734063a9a69763946094a9747692607292712190327097407430713064974297719470949374907474837043) = box27136_9_gram21_run0 :=
  box27136_9_gram21_run0_eq

def box27136_9_gram21 : Tree 12 := .close 32 0xa29792a6a296a974a274a6b34271423174906370734063a9a69763946094a9747692607292712190327097407430713064974297719470949374907474837043
theorem box27136_9_gram21_checked : box27136_9_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram21_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
