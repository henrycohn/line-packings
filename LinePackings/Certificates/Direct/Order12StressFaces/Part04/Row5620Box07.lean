module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.box5620_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.box5620_7_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.box5620_7_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.box5620_7_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.box5620_7_gram56

/-! # Gram checks for row 5620 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_7_gram3 : Tree 12 := .split 1 0x9843 7 9 (-160344178163677) box5620_7_gram4 box5620_7_gram29
private theorem box5620_7_gram3_checked : box5620_7_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram3_run box5620_7_gram3_left_eq box5620_7_gram3_right_eq box5620_7_gram4_checked box5620_7_gram29_checked

def box5620_7_gram2 : Tree 12 := .split 0 0x0 3 9 (-128022280355604) box5620_7_gram3 box5620_7_gram54
private theorem box5620_7_gram2_checked : box5620_7_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram2_run box5620_7_gram2_left_eq box5620_7_gram2_right_eq box5620_7_gram3_checked box5620_7_gram54_checked

def box5620_7_gram1 : Tree 12 := .split 18 0x603221303210826393629162326121303210326121303210326121303210326121303210 1 9 (106738709684075) box5620_7_gram2 box5620_7_gram55
private theorem box5620_7_gram1_checked : box5620_7_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram1_run box5620_7_gram1_left_eq box5620_7_gram1_right_eq box5620_7_gram2_checked box5620_7_gram55_checked

def box5620_7_gram0 : Tree 12 := .split 10 0x32612130321032612130321072a5a29532612130 7 9 (-113944985933378) box5620_7_gram1 box5620_7_gram56
private theorem box5620_7_gram0_checked : box5620_7_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_start = true :=
  Tree.checkToFrom_split_eq box5620_7_gram0_run box5620_7_gram0_left_eq box5620_7_gram0_right_eq box5620_7_gram1_checked box5620_7_gram56_checked

def box5620_7 : CoherenceTree 12 := .box box5620_7_gram0

theorem box5620_7_checked : box5620_7.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5620_7_gram0)
    box5620_7_start_eq box5620_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
