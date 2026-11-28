module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.box5674_7_gram122

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_7_gram3 : Tree 12 := .split 0 0x0 7 9 (-160344178163677) box5674_7_gram4 box5674_7_gram17
private theorem box5674_7_gram3_checked : box5674_7_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram3_run box5674_7_gram3_left_eq box5674_7_gram3_right_eq box5674_7_gram4_checked box5674_7_gram17_checked

def box5674_7_gram2 : Tree 12 := .split 0 0x0 3 9 (-128022280355604) box5674_7_gram3 box5674_7_gram54
private theorem box5674_7_gram2_checked : box5674_7_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram2_run box5674_7_gram2_left_eq box5674_7_gram2_right_eq box5674_7_gram3_checked box5674_7_gram54_checked

def box5674_7_gram1 : Tree 12 := .split 20 0x53205062603272303210213032109162326121303210326121303210326121303210326121303210 1 9 (106738709684075) box5674_7_gram2 box5674_7_gram63
private theorem box5674_7_gram1_checked : box5674_7_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram1_run box5674_7_gram1_left_eq box5674_7_gram1_right_eq box5674_7_gram2_checked box5674_7_gram63_checked

def box5674_7_gram71 : Tree 12 := .split 0 0x0 3 9 (-128022280355604) box5674_7_gram72 box5674_7_gram107
private theorem box5674_7_gram71_checked : box5674_7_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram71_run box5674_7_gram71_left_eq box5674_7_gram71_right_eq box5674_7_gram72_checked box5674_7_gram107_checked

def box5674_7_gram70 : Tree 12 := .split 4 0x5062603272303210 1 9 (106738709684075) box5674_7_gram71 box5674_7_gram122
private theorem box5674_7_gram70_checked : box5674_7_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram70_run box5674_7_gram70_left_eq box5674_7_gram70_right_eq box5674_7_gram71_checked box5674_7_gram122_checked

def box5674_7_gram0 : Tree 12 := .split 23 0x32612130321032612130321032612130321032612130321032612130321032612130321072a5a295b16332612130 7 9 (-113944985933378) box5674_7_gram1 box5674_7_gram70
private theorem box5674_7_gram0_checked : box5674_7_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_start = true :=
  Tree.checkToFrom_split_eq box5674_7_gram0_run box5674_7_gram0_left_eq box5674_7_gram0_right_eq box5674_7_gram1_checked box5674_7_gram70_checked

def box5674_7 : CoherenceTree 12 := .box box5674_7_gram0

theorem box5674_7_checked : box5674_7.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5674_7_gram0)
    box5674_7_start_eq box5674_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
