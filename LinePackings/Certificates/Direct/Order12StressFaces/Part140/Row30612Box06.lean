module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.box30612_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box06.box30612_6_gram14

/-! # Gram checks for row 30612 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30612_6_gram0 : Tree 12 := .split 8 0xa2b7a297914395b24061403131603140 8 10 (-115210183657350) box30612_6_gram1 box30612_6_gram14
private theorem box30612_6_gram0_checked : box30612_6_gram0.checkToFrom row30612Orientation.signs (fun _ => false) box30612_6_start = true :=
  Tree.checkToFrom_split_eq box30612_6_gram0_run box30612_6_gram0_left_eq box30612_6_gram0_right_eq box30612_6_gram1_checked box30612_6_gram14_checked

def box30612_6 : CoherenceTree 12 := .box box30612_6_gram0

theorem box30612_6_checked : box30612_6.withAngles row30612Pattern row30612Orientation.signs row30612Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30612Pattern) (s := row30612Orientation.signs) (cuts := row30612Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30612_6_gram0)
    box30612_6_start_eq box30612_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
