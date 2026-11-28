module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram0_left.bind (run row27689Orientation.signs 32 0xb18771b4b174b490b187b07371537031403143b9b3874375547153717351b485718575a3b5735471735185a775a373212130321075a885a72130321075a885a771302130321075a885a7327170417531))).map Grid.toRows)
private def box27689_11_gram1_run0 : Option (Grid 12) := box27689_11_gram1_run0Rows.map Grid.ofRows
private theorem box27689_11_gram1_run0_eq : (box27689_11_gram0_left.bind (run row27689Orientation.signs 32 0xb18771b4b174b490b187b07371537031403143b9b3874375547153717351b485718575a3b5735471735185a775a373212130321075a885a72130321075a885a771302130321075a885a7327170417531)) = box27689_11_gram1_run0 := by decide +kernel

private def box27689_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram1_run0.bind (run row27689Orientation.signs 8 0xb18771b4b174b490b187b07371537031))).map Grid.toRows)
private def box27689_11_gram1_run32 : Option (Grid 12) := box27689_11_gram1_run32Rows.map Grid.ofRows
private theorem box27689_11_gram1_run32_eq : (box27689_11_gram1_run0.bind (run row27689Orientation.signs 8 0xb18771b4b174b490b187b07371537031)) = box27689_11_gram1_run32 := by decide +kernel

private theorem box27689_11_gram1_run : box27689_11_gram0_left.bind (run row27689Orientation.signs 40 0xb18771b4b174b490b187b07371537031403143b9b3874375547153717351b485718575a3b5735471735185a775a373212130321075a885a72130321075a885a771302130321075a885a7327170417531) = box27689_11_gram1_run32 :=
  run_from_eq row27689Orientation.signs 32 8 0xb18771b4b174b490b187b07371537031403143b9b3874375547153717351b485718575a3b5735471735185a775a373212130321075a885a72130321075a885a771302130321075a885a7327170417531 box27689_11_gram1_run0_eq (box27689_11_gram1_run32_eq)

def box27689_11_gram1 : Tree 12 := .close 40 0xb18771b4b174b490b187b07371537031403143b9b3874375547153717351b485718575a3b5735471735185a775a373212130321075a885a72130321075a885a771302130321075a885a7327170417531
theorem box27689_11_gram1_checked : box27689_11_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
