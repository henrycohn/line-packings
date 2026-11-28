module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.box23069_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11.box23069_11_gram34

/-! # Gram checks for row 23069 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23069_11_gram0 : Tree 12 := .split 10 0x2153a9602130321095b7a064b273a2738273a073 8 9 (115906242516301) box23069_11_gram1 box23069_11_gram34
private theorem box23069_11_gram0_checked : box23069_11_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_11_start = true :=
  Tree.checkToFrom_split_eq box23069_11_gram0_run box23069_11_gram0_left_eq box23069_11_gram0_right_eq box23069_11_gram1_checked box23069_11_gram34_checked

def box23069_11 : CoherenceTree 12 := .box box23069_11_gram0

theorem box23069_11_checked : box23069_11.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23069_11_gram0)
    box23069_11_start_eq box23069_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
