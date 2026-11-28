module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.box30343_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.box30343_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.box30343_10_gram24

/-! # Gram checks for row 30343 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_10_gram1 : Tree 12 := .split 0 0x0 1 7 (-136345740476421) box30343_10_gram2 box30343_10_gram11
private theorem box30343_10_gram1_checked : box30343_10_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram1_run box30343_10_gram1_left_eq box30343_10_gram1_right_eq box30343_10_gram2_checked box30343_10_gram11_checked

def box30343_10_gram0 : Tree 12 := .split 10 0x74ba64a86398ba86a1b471b4b154719354b17230 1 7 (-82080230309100) box30343_10_gram1 box30343_10_gram24
private theorem box30343_10_gram0_checked : box30343_10_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_start = true :=
  Tree.checkToFrom_split_eq box30343_10_gram0_run box30343_10_gram0_left_eq box30343_10_gram0_right_eq box30343_10_gram1_checked box30343_10_gram24_checked

def box30343_10 : CoherenceTree 12 := .box box30343_10_gram0

theorem box30343_10_checked : box30343_10.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30343_10_gram0)
    box30343_10_start_eq box30343_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
