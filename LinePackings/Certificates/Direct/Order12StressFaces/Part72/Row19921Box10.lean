module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.box19921_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.box19921_10_gram22

/-! # Gram checks for row 19921 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_10_gram0 : Tree 12 := .split 22 0xb3a7a3b7b3a7a3b7b3a7a3b7b3a77051502121303210a3b7b3a7b26521534351425121303210b3a821535471 1 11 (114797949425744) box19921_10_gram1 box19921_10_gram22
private theorem box19921_10_gram0_checked : box19921_10_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_start = true :=
  Tree.checkToFrom_split_eq box19921_10_gram0_run box19921_10_gram0_left_eq box19921_10_gram0_right_eq box19921_10_gram1_checked box19921_10_gram22_checked

def box19921_10 : CoherenceTree 12 := .box box19921_10_gram0

theorem box19921_10_checked : box19921_10.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19921_10_gram0)
    box19921_10_start_eq box19921_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
