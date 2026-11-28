module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.box23068_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.box23068_2_gram22

/-! # Gram checks for row 23068 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_2_gram0 : Tree 12 := .split 14 0x712070942153703274602130321021537032b4814390327021303210 1 11 (79150532656403) box23068_2_gram1 box23068_2_gram22
private theorem box23068_2_gram0_checked : box23068_2_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_start = true :=
  Tree.checkToFrom_split_eq box23068_2_gram0_run box23068_2_gram0_left_eq box23068_2_gram0_right_eq box23068_2_gram1_checked box23068_2_gram22_checked

def box23068_2 : CoherenceTree 12 := .box box23068_2_gram0

theorem box23068_2_checked : box23068_2.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box23068_2_gram0)
    box23068_2_start_eq box23068_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
