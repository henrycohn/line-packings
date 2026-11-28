module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.box30129_3_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.box30129_3_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.box30129_3_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03.box30129_3_gram114

/-! # Gram checks for row 30129 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_3_gram2 : Tree 12 := .split 0 0x0 2 8 (-128613756509693) box30129_3_gram3 box30129_3_gram42
private theorem box30129_3_gram2_checked : box30129_3_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram2_run box30129_3_gram2_left_eq box30129_3_gram2_right_eq box30129_3_gram3_checked box30129_3_gram42_checked

def box30129_3_gram1 : Tree 12 := .split 0 0x0 4 5 (113378073571005) box30129_3_gram2 box30129_3_gram61
private theorem box30129_3_gram1_checked : box30129_3_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_3_gram1_run box30129_3_gram1_left_eq box30129_3_gram1_right_eq box30129_3_gram2_checked box30129_3_gram61_checked

def box30129_3_gram0 : Tree 12 := .split 4 0x85ba82b581a465b2 2 8 (-51961886253141) box30129_3_gram1 box30129_3_gram114
private theorem box30129_3_gram0_checked : box30129_3_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_3_start = true :=
  Tree.checkToFrom_split_eq box30129_3_gram0_run box30129_3_gram0_left_eq box30129_3_gram0_right_eq box30129_3_gram1_checked box30129_3_gram114_checked

def box30129_3 : CoherenceTree 12 := .box box30129_3_gram0

theorem box30129_3_checked : box30129_3.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30129_3_gram0)
    box30129_3_start_eq box30129_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
