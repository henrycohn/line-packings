module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

/-! # Gram checks for row 21998 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram0_left.bind (run row21998Orientation.signs 18 0x61b2b682b1826182b690218081208210b0989083b2532153b83280323251532121808230))).map Grid.toRows)
private def box21998_8_gram1_run0 : Option (Grid 12) := box21998_8_gram1_run0Rows.map Grid.ofRows
private theorem box21998_8_gram1_run0_eq : (box21998_8_gram0_left.bind (run row21998Orientation.signs 18 0x61b2b682b1826182b690218081208210b0989083b2532153b83280323251532121808230)) = box21998_8_gram1_run0 := by decide +kernel

private theorem box21998_8_gram1_run : box21998_8_gram0_left.bind (run row21998Orientation.signs 18 0x61b2b682b1826182b690218081208210b0989083b2532153b83280323251532121808230) = box21998_8_gram1_run0 :=
  box21998_8_gram1_run0_eq

def box21998_8_gram1 : Tree 12 := .close 18 0x61b2b682b1826182b690218081208210b0989083b2532153b83280323251532121808230
theorem box21998_8_gram1_checked : box21998_8_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
