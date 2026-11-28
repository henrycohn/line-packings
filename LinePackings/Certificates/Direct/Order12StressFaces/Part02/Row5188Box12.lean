module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.box5188_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.box5188_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.box5188_12_gram42

/-! # Gram checks for row 5188 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_12_gram1 : Tree 12 := .split 20 0x42103210213032103261723021303210326121303210326121303210326121303210326121303210 3 9 (-110274013791176) box5188_12_gram2 box5188_12_gram15
private theorem box5188_12_gram1_checked : box5188_12_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram1_run box5188_12_gram1_left_eq box5188_12_gram1_right_eq box5188_12_gram2_checked box5188_12_gram15_checked

def box5188_12_gram0 : Tree 12 := .split 8 0x714365b240314371b48575a471434371 2 9 (115134239152676) box5188_12_gram1 box5188_12_gram42
private theorem box5188_12_gram0_checked : box5188_12_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_start = true :=
  Tree.checkToFrom_split_eq box5188_12_gram0_run box5188_12_gram0_left_eq box5188_12_gram0_right_eq box5188_12_gram1_checked box5188_12_gram42_checked

def box5188_12 : CoherenceTree 12 := .box box5188_12_gram0

theorem box5188_12_checked : box5188_12.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5188_12_gram0)
    box5188_12_start_eq box5188_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
