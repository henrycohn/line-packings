module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.box23069_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.box23069_10_gram28

/-! # Gram checks for row 23069 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23069_10_gram0 : Tree 12 := .split 13 0x2130215332102153a9602130321095b7a064b273a2738273a073 8 9 (115860414218537) box23069_10_gram1 box23069_10_gram28
private theorem box23069_10_gram0_checked : box23069_10_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_start = true :=
  Tree.checkToFrom_split_eq box23069_10_gram0_run box23069_10_gram0_left_eq box23069_10_gram0_right_eq box23069_10_gram1_checked box23069_10_gram28_checked

def box23069_10 : CoherenceTree 12 := .box box23069_10_gram0

theorem box23069_10_checked : box23069_10.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23069_10_gram0)
    box23069_10_start_eq box23069_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
