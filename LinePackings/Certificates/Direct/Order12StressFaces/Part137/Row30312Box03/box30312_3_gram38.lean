module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.Bounds

/-! # Gram checks for row 30312 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram0_right.bind (run row30312Orientation.signs 32 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761762121a672a561526571a761762121a672a5615265a16571a761615265a1657121a6615265a16571615265a16571615265a1657121a6617221a6615276a165a1))).map Grid.toRows)
private def box30312_3_gram38_run0 : Option (Grid 12) := box30312_3_gram38_run0Rows.map Grid.ofRows
private theorem box30312_3_gram38_run0_eq : (box30312_3_gram0_right.bind (run row30312Orientation.signs 32 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761762121a672a561526571a761762121a672a5615265a16571a761615265a1657121a6615265a16571615265a16571615265a1657121a6617221a6615276a165a1)) = box30312_3_gram38_run0 := by decide +kernel

private def box30312_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram38_run0.bind (run row30312Orientation.signs 20 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761))).map Grid.toRows)
private def box30312_3_gram38_run32 : Option (Grid 12) := box30312_3_gram38_run32Rows.map Grid.ofRows
private theorem box30312_3_gram38_run32_eq : (box30312_3_gram38_run0.bind (run row30312Orientation.signs 20 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761)) = box30312_3_gram38_run32 := by decide +kernel

private theorem box30312_3_gram38_run : box30312_3_gram0_right.bind (run row30312Orientation.signs 52 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761762121a672a561526571a761762121a672a5615265a16571a761615265a1657121a6615265a16571615265a16571615265a1657121a6617221a6615276a165a1) = box30312_3_gram38_run32 :=
  run_from_eq row30312Orientation.signs 32 20 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761762121a672a561526571a761762121a672a5615265a16571a761615265a1657121a6615265a16571615265a16571615265a1657121a6617221a6615276a165a1 box30312_3_gram38_run0_eq (box30312_3_gram38_run32_eq)

def box30312_3_gram38 : Tree 12 := .close 52 0x5162615265a16571762121a672a5a162615265a16571a761762121a672a5a295a97561526571a761762121a672a561526571a761762121a672a5615265a16571a761615265a1657121a6615265a16571615265a16571615265a1657121a6617221a6615276a165a1
theorem box30312_3_gram38_checked : box30312_3_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram38_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
