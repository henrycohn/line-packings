module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.box26397_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.box26397_8_gram22

/-! # Gram checks for row 26397 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_8_gram0 : Tree 12 := .split 10 0x75a971b895a3a793a04390435261b06160312160 4 7 (-114671920349500) box26397_8_gram1 box26397_8_gram22
private theorem box26397_8_gram0_checked : box26397_8_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_start = true :=
  Tree.checkToFrom_split_eq box26397_8_gram0_run box26397_8_gram0_left_eq box26397_8_gram0_right_eq box26397_8_gram1_checked box26397_8_gram22_checked

def box26397_8 : CoherenceTree 12 := .box box26397_8_gram0

theorem box26397_8_checked : box26397_8.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26397_8_gram0)
    box26397_8_start_eq box26397_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
