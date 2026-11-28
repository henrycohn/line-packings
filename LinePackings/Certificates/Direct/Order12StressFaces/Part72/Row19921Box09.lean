module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.box19921_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.box19921_9_gram16

/-! # Gram checks for row 19921 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_9_gram0 : Tree 12 := .split 17 0xb3a7a3b7b3a7b265a3b7b3a77051502121303210a3b72153425121303210b3a85471 1 11 (114557151886240) box19921_9_gram1 box19921_9_gram16
private theorem box19921_9_gram0_checked : box19921_9_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_start = true :=
  Tree.checkToFrom_split_eq box19921_9_gram0_run box19921_9_gram0_left_eq box19921_9_gram0_right_eq box19921_9_gram1_checked box19921_9_gram16_checked

def box19921_9 : CoherenceTree 12 := .box box19921_9_gram0

theorem box19921_9_checked : box19921_9.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19921_9_gram0)
    box19921_9_start_eq box19921_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
