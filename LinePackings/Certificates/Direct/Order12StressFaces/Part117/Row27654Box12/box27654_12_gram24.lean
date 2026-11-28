module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

/-! # Gram checks for row 27654 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram23_left.bind (run row27654Orientation.signs 17 0x875187418521849071802180847081709830872085b784b770828071872087108072))).map Grid.toRows)
private def box27654_12_gram24_run0 : Option (Grid 12) := box27654_12_gram24_run0Rows.map Grid.ofRows
private theorem box27654_12_gram24_run0_eq : (box27654_12_gram23_left.bind (run row27654Orientation.signs 17 0x875187418521849071802180847081709830872085b784b770828071872087108072)) = box27654_12_gram24_run0 := by decide +kernel

private theorem box27654_12_gram24_run : box27654_12_gram23_left.bind (run row27654Orientation.signs 17 0x875187418521849071802180847081709830872085b784b770828071872087108072) = box27654_12_gram24_run0 :=
  box27654_12_gram24_run0_eq

def box27654_12_gram24 : Tree 12 := .close 17 0x875187418521849071802180847081709830872085b784b770828071872087108072
theorem box27654_12_gram24_checked : box27654_12_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram24_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
