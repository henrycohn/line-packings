module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.box5188_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.box5188_13_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.box5188_13_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.box5188_13_gram44

/-! # Gram checks for row 5188 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_13_gram15 : Tree 12 := .split 0 0x0 2 9 (71446237879838) box5188_13_gram16 box5188_13_gram35
private theorem box5188_13_gram15_checked : box5188_13_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram15_run box5188_13_gram15_left_eq box5188_13_gram15_right_eq box5188_13_gram16_checked box5188_13_gram35_checked

def box5188_13_gram1 : Tree 12 := .split 18 0x421032103261723021303210326121303210326121303210326121303210326121303210 3 9 (-110294559908194) box5188_13_gram2 box5188_13_gram15
private theorem box5188_13_gram1_checked : box5188_13_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram1_run box5188_13_gram1_left_eq box5188_13_gram1_right_eq box5188_13_gram2_checked box5188_13_gram15_checked

def box5188_13_gram0 : Tree 12 := .split 6 0x40314371b48575a4714365b2 2 9 (115210183657349) box5188_13_gram1 box5188_13_gram44
private theorem box5188_13_gram0_checked : box5188_13_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_start = true :=
  Tree.checkToFrom_split_eq box5188_13_gram0_run box5188_13_gram0_left_eq box5188_13_gram0_right_eq box5188_13_gram1_checked box5188_13_gram44_checked

def box5188_13 : CoherenceTree 12 := .box box5188_13_gram0

theorem box5188_13_checked : box5188_13.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5188_13_gram0)
    box5188_13_start_eq box5188_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
