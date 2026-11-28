module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box06.box14881_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box06.box14881_6_gram12

/-! # Gram checks for row 14881 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_6_gram0 : Tree 12 := .split 23 0xb285321082b5b2852130321082b5b2852130321082b5b285948021303210b09782b5b2855183b081408121303210 1 11 (106048864008182) box14881_6_gram1 box14881_6_gram12
private theorem box14881_6_gram0_checked : box14881_6_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_start = true :=
  Tree.checkToFrom_split_eq box14881_6_gram0_run box14881_6_gram0_left_eq box14881_6_gram0_right_eq box14881_6_gram1_checked box14881_6_gram12_checked

def box14881_6 : CoherenceTree 12 := .box box14881_6_gram0

theorem box14881_6_checked : box14881_6.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box14881_6_gram0)
    box14881_6_start_eq box14881_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
