module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.box5188_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.box5188_11_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.box5188_11_gram40

/-! # Gram checks for row 5188 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_11_gram1 : Tree 12 := .split 14 0x42103210723021303210326121303210326121303210326121303210 3 9 (-110251804750424) box5188_11_gram2 box5188_11_gram15
private theorem box5188_11_gram1_checked : box5188_11_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram1_run box5188_11_gram1_left_eq box5188_11_gram1_right_eq box5188_11_gram2_checked box5188_11_gram15_checked

def box5188_11_gram0 : Tree 12 := .split 7 0x4031714365b24371b48575a47143 2 9 (115052523533644) box5188_11_gram1 box5188_11_gram40
private theorem box5188_11_gram0_checked : box5188_11_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_start = true :=
  Tree.checkToFrom_split_eq box5188_11_gram0_run box5188_11_gram0_left_eq box5188_11_gram0_right_eq box5188_11_gram1_checked box5188_11_gram40_checked

def box5188_11 : CoherenceTree 12 := .box box5188_11_gram0

theorem box5188_11_checked : box5188_11.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5188_11_gram0)
    box5188_11_start_eq box5188_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
