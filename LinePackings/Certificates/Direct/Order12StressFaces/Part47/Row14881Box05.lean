module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.box14881_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05.box14881_5_gram12

/-! # Gram checks for row 14881 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_5_gram0 : Tree 12 := .split 14 0xb285321082b5b2852130321082b5b28521303210b0974081b0412130 1 11 (107572066110548) box14881_5_gram1 box14881_5_gram12
private theorem box14881_5_gram0_checked : box14881_5_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_5_start = true :=
  Tree.checkToFrom_split_eq box14881_5_gram0_run box14881_5_gram0_left_eq box14881_5_gram0_right_eq box14881_5_gram1_checked box14881_5_gram12_checked

def box14881_5 : CoherenceTree 12 := .box box14881_5_gram0

theorem box14881_5_checked : box14881_5.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box14881_5_gram0)
    box14881_5_start_eq box14881_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
