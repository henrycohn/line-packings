module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.box30343_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.box30343_11_gram26

/-! # Gram checks for row 30343 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_11_gram0 : Tree 12 := .split 8 0x74ba64a86398ba86a1b471b471937230 1 7 (-83770105889317) box30343_11_gram1 box30343_11_gram26
private theorem box30343_11_gram0_checked : box30343_11_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_start = true :=
  Tree.checkToFrom_split_eq box30343_11_gram0_run box30343_11_gram0_left_eq box30343_11_gram0_right_eq box30343_11_gram1_checked box30343_11_gram26_checked

def box30343_11 : CoherenceTree 12 := .box box30343_11_gram0

theorem box30343_11_checked : box30343_11.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30343_11_gram0)
    box30343_11_start_eq box30343_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
