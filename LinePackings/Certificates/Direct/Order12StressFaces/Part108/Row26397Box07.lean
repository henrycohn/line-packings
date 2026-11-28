module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.box26397_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.box26397_7_gram22

/-! # Gram checks for row 26397 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_7_gram0 : Tree 12 := .split 7 0x95a3a04390435261b06160313210 4 7 (-113944985933378) box26397_7_gram1 box26397_7_gram22
private theorem box26397_7_gram0_checked : box26397_7_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_start = true :=
  Tree.checkToFrom_split_eq box26397_7_gram0_run box26397_7_gram0_left_eq box26397_7_gram0_right_eq box26397_7_gram1_checked box26397_7_gram22_checked

def box26397_7 : CoherenceTree 12 := .box box26397_7_gram0

theorem box26397_7_checked : box26397_7.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26397_7_gram0)
    box26397_7_start_eq box26397_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
