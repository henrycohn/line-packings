module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram52_right.bind (run row30664Orientation.signs 32 0xb4a7b4878476a7b5b895869576838463985364baa6b953b943b963a953a86497a7b697b675b6b59643868476869597647364a8937683b9539853865364baa6b953b943b964b7b492))).map Grid.toRows)
private def box30664_12_gram72_run0 : Option (Grid 12) := box30664_12_gram72_run0Rows.map Grid.ofRows
private theorem box30664_12_gram72_run0_eq : (box30664_12_gram52_right.bind (run row30664Orientation.signs 32 0xb4a7b4878476a7b5b895869576838463985364baa6b953b943b963a953a86497a7b697b675b6b59643868476869597647364a8937683b9539853865364baa6b953b943b964b7b492)) = box30664_12_gram72_run0 := by decide +kernel

private def box30664_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram72_run0.bind (run row30664Orientation.signs 4 0xb4a7b4878476a7b5))).map Grid.toRows)
private def box30664_12_gram72_run32 : Option (Grid 12) := box30664_12_gram72_run32Rows.map Grid.ofRows
private theorem box30664_12_gram72_run32_eq : (box30664_12_gram72_run0.bind (run row30664Orientation.signs 4 0xb4a7b4878476a7b5)) = box30664_12_gram72_run32 := by decide +kernel

private theorem box30664_12_gram72_run : box30664_12_gram52_right.bind (run row30664Orientation.signs 36 0xb4a7b4878476a7b5b895869576838463985364baa6b953b943b963a953a86497a7b697b675b6b59643868476869597647364a8937683b9539853865364baa6b953b943b964b7b492) = box30664_12_gram72_run32 :=
  run_from_eq row30664Orientation.signs 32 4 0xb4a7b4878476a7b5b895869576838463985364baa6b953b943b963a953a86497a7b697b675b6b59643868476869597647364a8937683b9539853865364baa6b953b943b964b7b492 box30664_12_gram72_run0_eq (box30664_12_gram72_run32_eq)

def box30664_12_gram72 : Tree 12 := .close 36 0xb4a7b4878476a7b5b895869576838463985364baa6b953b943b963a953a86497a7b697b675b6b59643868476869597647364a8937683b9539853865364baa6b953b943b964b7b492
theorem box30664_12_gram72_checked : box30664_12_gram72.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram72_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
