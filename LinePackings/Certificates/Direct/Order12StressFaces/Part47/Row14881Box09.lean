module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.box14881_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.box14881_9_gram12

/-! # Gram checks for row 14881 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_9_gram0 : Tree 12 := .split 14 0xb285321082b5b2852130321082b5b285213032109480b097b0814081 1 11 (102186645597524) box14881_9_gram1 box14881_9_gram12
private theorem box14881_9_gram0_checked : box14881_9_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_start = true :=
  Tree.checkToFrom_split_eq box14881_9_gram0_run box14881_9_gram0_left_eq box14881_9_gram0_right_eq box14881_9_gram1_checked box14881_9_gram12_checked

def box14881_9 : CoherenceTree 12 := .box box14881_9_gram0

theorem box14881_9_checked : box14881_9.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14881_9_gram0)
    box14881_9_start_eq box14881_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
