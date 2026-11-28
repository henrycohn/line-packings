module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

/-! # Gram checks for row 29512 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram36_left.bind (run row29512Orientation.signs 32 0x83708740734070a8a09883a5a974809390838371907185a683a5a685a784947397818541847081a454a3a1408140a374a07487408130a784a0828470837087408720))).map Grid.toRows)
private def box29512_8_gram37_run0 : Option (Grid 12) := box29512_8_gram37_run0Rows.map Grid.ofRows
private theorem box29512_8_gram37_run0_eq : (box29512_8_gram36_left.bind (run row29512Orientation.signs 32 0x83708740734070a8a09883a5a974809390838371907185a683a5a685a784947397818541847081a454a3a1408140a374a07487408130a784a0828470837087408720)) = box29512_8_gram37_run0 := by decide +kernel

private def box29512_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram37_run0.bind (run row29512Orientation.signs 1 0x8370))).map Grid.toRows)
private def box29512_8_gram37_run32 : Option (Grid 12) := box29512_8_gram37_run32Rows.map Grid.ofRows
private theorem box29512_8_gram37_run32_eq : (box29512_8_gram37_run0.bind (run row29512Orientation.signs 1 0x8370)) = box29512_8_gram37_run32 := by decide +kernel

private theorem box29512_8_gram37_run : box29512_8_gram36_left.bind (run row29512Orientation.signs 33 0x83708740734070a8a09883a5a974809390838371907185a683a5a685a784947397818541847081a454a3a1408140a374a07487408130a784a0828470837087408720) = box29512_8_gram37_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x83708740734070a8a09883a5a974809390838371907185a683a5a685a784947397818541847081a454a3a1408140a374a07487408130a784a0828470837087408720 box29512_8_gram37_run0_eq (box29512_8_gram37_run32_eq)

def box29512_8_gram37 : Tree 12 := .close 33 0x83708740734070a8a09883a5a974809390838371907185a683a5a685a784947397818541847081a454a3a1408140a374a07487408130a784a0828470837087408720
theorem box29512_8_gram37_checked : box29512_8_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram37_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
