module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.box30664_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10.box30664_10_gram36

/-! # Gram checks for row 30664 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30664_10_gram0 : Tree 12 := .split 4 0xb9a6a6b840927042 6 7 (118321138968950) box30664_10_gram1 box30664_10_gram36
private theorem box30664_10_gram0_checked : box30664_10_gram0.checkToFrom row30664Orientation.signs (fun _ => false) box30664_10_start = true :=
  Tree.checkToFrom_split_eq box30664_10_gram0_run box30664_10_gram0_left_eq box30664_10_gram0_right_eq box30664_10_gram1_checked box30664_10_gram36_checked

def box30664_10 : CoherenceTree 12 := .box box30664_10_gram0

theorem box30664_10_checked : box30664_10.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30664Pattern) (s := row30664Orientation.signs) (cuts := row30664Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30664_10_gram0)
    box30664_10_start_eq box30664_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
