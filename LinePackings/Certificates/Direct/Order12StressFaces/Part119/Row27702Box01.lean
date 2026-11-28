module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.box27702_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.box27702_1_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.box27702_1_gram66

/-! # Gram checks for row 27702 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_1_gram1 : Tree 12 := .split 0 0x0 3 11 (-123017388743602) box27702_1_gram2 box27702_1_gram31
private theorem box27702_1_gram1_checked : box27702_1_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram1_run box27702_1_gram1_left_eq box27702_1_gram1_right_eq box27702_1_gram2_checked box27702_1_gram31_checked

def box27702_1_gram0 : Tree 12 := .split 17 0xb296321092b6b2962130321092b6b2962130321092b621303210b296213091403210 1 11 (104856942486389) box27702_1_gram1 box27702_1_gram66
private theorem box27702_1_gram0_checked : box27702_1_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_start = true :=
  Tree.checkToFrom_split_eq box27702_1_gram0_run box27702_1_gram0_left_eq box27702_1_gram0_right_eq box27702_1_gram1_checked box27702_1_gram66_checked

def box27702_1 : CoherenceTree 12 := .box box27702_1_gram0

theorem box27702_1_checked : box27702_1.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27702_1_gram0)
    box27702_1_start_eq box27702_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
