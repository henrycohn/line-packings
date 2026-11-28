module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.box19921_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11.box19921_11_gram28

/-! # Gram checks for row 19921 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_11_gram0 : Tree 12 := .split 20 0x63b8b3a77051502121303210a3b7b3a7b265215365b24351425121303210b3a8a3b7b3a721535471 1 11 (115033097089776) box19921_11_gram1 box19921_11_gram28
private theorem box19921_11_gram0_checked : box19921_11_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_11_start = true :=
  Tree.checkToFrom_split_eq box19921_11_gram0_run box19921_11_gram0_left_eq box19921_11_gram0_right_eq box19921_11_gram1_checked box19921_11_gram28_checked

def box19921_11 : CoherenceTree 12 := .box box19921_11_gram0

theorem box19921_11_checked : box19921_11.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19921_11_gram0)
    box19921_11_start_eq box19921_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
