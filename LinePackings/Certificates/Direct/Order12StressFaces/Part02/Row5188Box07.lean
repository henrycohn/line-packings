module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.box5188_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.box5188_7_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.box5188_7_gram36

/-! # Gram checks for row 5188 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_7_gram1 : Tree 12 := .split 11 0x21303210603232617230213032103261213032103261 3 9 (-110144582056350) box5188_7_gram2 box5188_7_gram15
private theorem box5188_7_gram1_checked : box5188_7_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram1_run box5188_7_gram1_left_eq box5188_7_gram1_right_eq box5188_7_gram2_checked box5188_7_gram15_checked

def box5188_7_gram0 : Tree 12 := .split 21 0x213032103261403121303210714343713261213032107143326121303210326121303210b48575a465b2 2 9 (113944985933378) box5188_7_gram1 box5188_7_gram36
private theorem box5188_7_gram0_checked : box5188_7_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_start = true :=
  Tree.checkToFrom_split_eq box5188_7_gram0_run box5188_7_gram0_left_eq box5188_7_gram0_right_eq box5188_7_gram1_checked box5188_7_gram36_checked

def box5188_7 : CoherenceTree 12 := .box box5188_7_gram0

theorem box5188_7_checked : box5188_7.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5188_7_gram0)
    box5188_7_start_eq box5188_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
