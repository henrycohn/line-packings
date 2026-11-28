module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.box14881_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.box14881_7_gram10

/-! # Gram checks for row 14881 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_7_gram0 : Tree 12 := .split 20 0xb285321082b5b2852130321082b5b2852130321082b5b2852130321082b5b097b084518340812130 1 11 (104521380981155) box14881_7_gram1 box14881_7_gram10
private theorem box14881_7_gram0_checked : box14881_7_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_start = true :=
  Tree.checkToFrom_split_eq box14881_7_gram0_run box14881_7_gram0_left_eq box14881_7_gram0_right_eq box14881_7_gram1_checked box14881_7_gram10_checked

def box14881_7 : CoherenceTree 12 := .box box14881_7_gram0

theorem box14881_7_checked : box14881_7.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box14881_7_gram0)
    box14881_7_start_eq box14881_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
