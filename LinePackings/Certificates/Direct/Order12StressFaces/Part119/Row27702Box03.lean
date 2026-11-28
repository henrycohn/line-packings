module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.box27702_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.box27702_3_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.box27702_3_gram68

/-! # Gram checks for row 27702 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_3_gram1 : Tree 12 := .split 0 0x0 3 11 (-124132867808171) box27702_3_gram2 box27702_3_gram33
private theorem box27702_3_gram1_checked : box27702_3_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram1_run box27702_3_gram1_left_eq box27702_3_gram1_right_eq box27702_3_gram2_checked box27702_3_gram33_checked

def box27702_3_gram0 : Tree 12 := .split 16 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b195b0419140 1 11 (105245734053838) box27702_3_gram1 box27702_3_gram68
private theorem box27702_3_gram0_checked : box27702_3_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_start = true :=
  Tree.checkToFrom_split_eq box27702_3_gram0_run box27702_3_gram0_left_eq box27702_3_gram0_right_eq box27702_3_gram1_checked box27702_3_gram68_checked

def box27702_3 : CoherenceTree 12 := .box box27702_3_gram0

theorem box27702_3_checked : box27702_3.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27702_3_gram0)
    box27702_3_start_eq box27702_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
