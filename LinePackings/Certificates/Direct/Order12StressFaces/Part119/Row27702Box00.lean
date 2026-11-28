module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.box27702_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.box27702_0_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.box27702_0_gram70

/-! # Gram checks for row 27702 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_0_gram1 : Tree 12 := .split 0 0x0 3 11 (-122461523356815) box27702_0_gram2 box27702_0_gram35
private theorem box27702_0_gram1_checked : box27702_0_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram1_run box27702_0_gram1_left_eq box27702_0_gram1_right_eq box27702_0_gram2_checked box27702_0_gram35_checked

def box27702_0_gram0 : Tree 12 := .split 14 0x321092b6b2962130321092b6b2962130321092b6b296213092b69140 1 11 (104655974848984) box27702_0_gram1 box27702_0_gram70
private theorem box27702_0_gram0_checked : box27702_0_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_start = true :=
  Tree.checkToFrom_split_eq box27702_0_gram0_run box27702_0_gram0_left_eq box27702_0_gram0_right_eq box27702_0_gram1_checked box27702_0_gram70_checked

def box27702_0 : CoherenceTree 12 := .box box27702_0_gram0

theorem box27702_0_checked : box27702_0.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27702_0_gram0)
    box27702_0_start_eq box27702_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
