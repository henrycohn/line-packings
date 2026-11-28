module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.box30336_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.box30336_6_gram8

/-! # Gram checks for row 30336 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30336_6_gram0 : Tree 12 := .split 3 0x326082a37263 4 7 (-113219021286511) box30336_6_gram1 box30336_6_gram8
private theorem box30336_6_gram0_checked : box30336_6_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_start = true :=
  Tree.checkToFrom_split_eq box30336_6_gram0_run box30336_6_gram0_left_eq box30336_6_gram0_right_eq box30336_6_gram1_checked box30336_6_gram8_checked

def box30336_6 : CoherenceTree 12 := .box box30336_6_gram0

theorem box30336_6_checked : box30336_6.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30336_6_gram0)
    box30336_6_start_eq box30336_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
