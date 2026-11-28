module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.box27641_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.box27641_10_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.box27641_10_gram38

/-! # Gram checks for row 27641 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27641_10_gram8 : Tree 12 := .split 0 0x0 1 9 (129477731668083) box27641_10_gram9 box27641_10_gram38
private theorem box27641_10_gram8_checked : box27641_10_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram8_run box27641_10_gram8_left_eq box27641_10_gram8_right_eq box27641_10_gram9_checked box27641_10_gram38_checked

def box27641_10_gram0 : Tree 12 := .split 4 0xa897918491538531 5 9 (-104562128766106) box27641_10_gram1 box27641_10_gram8
private theorem box27641_10_gram0_checked : box27641_10_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_start = true :=
  Tree.checkToFrom_split_eq box27641_10_gram0_run box27641_10_gram0_left_eq box27641_10_gram0_right_eq box27641_10_gram1_checked box27641_10_gram8_checked

def box27641_10 : CoherenceTree 12 := .box box27641_10_gram0

theorem box27641_10_checked : box27641_10.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27641_10_gram0)
    box27641_10_start_eq box27641_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
