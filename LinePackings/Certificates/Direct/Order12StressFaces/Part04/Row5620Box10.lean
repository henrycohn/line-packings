module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.box5620_10_gram146

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_10_gram50 : Tree 12 := .split 1 0x9063 7 9 (-139059443395828) box5620_10_gram51 box5620_10_gram66
private theorem box5620_10_gram50_checked : box5620_10_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram50_run box5620_10_gram50_left_eq box5620_10_gram50_right_eq box5620_10_gram51_checked box5620_10_gram66_checked

def box5620_10_gram42 : Tree 12 := .split 0 0x0 3 9 (-168393114622709) box5620_10_gram43 box5620_10_gram50
private theorem box5620_10_gram42_checked : box5620_10_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram42_run box5620_10_gram42_left_eq box5620_10_gram42_right_eq box5620_10_gram43_checked box5620_10_gram50_checked

def box5620_10_gram41 : Tree 12 := .split 1 0x7263 1 9 (66115196030450) box5620_10_gram42 box5620_10_gram79
private theorem box5620_10_gram41_checked : box5620_10_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram41_run box5620_10_gram41_left_eq box5620_10_gram41_right_eq box5620_10_gram42_checked box5620_10_gram79_checked

def box5620_10_gram3 : Tree 12 := .split 1 0x9843 7 9 (-161990188302143) box5620_10_gram4 box5620_10_gram41
private theorem box5620_10_gram3_checked : box5620_10_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram3_run box5620_10_gram3_left_eq box5620_10_gram3_right_eq box5620_10_gram4_checked box5620_10_gram41_checked

def box5620_10_gram2 : Tree 12 := .split 0 0x0 3 9 (-128934551130644) box5620_10_gram3 box5620_10_gram80
private theorem box5620_10_gram2_checked : box5620_10_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram2_run box5620_10_gram2_left_eq box5620_10_gram2_right_eq box5620_10_gram3_checked box5620_10_gram80_checked

def box5620_10_gram1 : Tree 12 := .split 17 0x60323210213032108263326121303210326121303210326121303210326121303210 1 9 (107824673196651) box5620_10_gram2 box5620_10_gram89
private theorem box5620_10_gram1_checked : box5620_10_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram1_run box5620_10_gram1_left_eq box5620_10_gram1_right_eq box5620_10_gram2_checked box5620_10_gram89_checked

def box5620_10_gram92 : Tree 12 := .split 1 0x9843 7 9 (-70267208676881) box5620_10_gram93 box5620_10_gram126
private theorem box5620_10_gram92_checked : box5620_10_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram92_run box5620_10_gram92_left_eq box5620_10_gram92_right_eq box5620_10_gram93_checked box5620_10_gram126_checked

def box5620_10_gram91 : Tree 12 := .split 0 0x0 3 9 (-128934551130644) box5620_10_gram92 box5620_10_gram137
private theorem box5620_10_gram91_checked : box5620_10_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram90_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram91_run box5620_10_gram91_left_eq box5620_10_gram91_right_eq box5620_10_gram92_checked box5620_10_gram137_checked

def box5620_10_gram90 : Tree 12 := .split 17 0x60327230213032103261213032103261213032108263326121303210326121303210 1 9 (107824673196651) box5620_10_gram91 box5620_10_gram146
private theorem box5620_10_gram90_checked : box5620_10_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram90_run box5620_10_gram90_left_eq box5620_10_gram90_right_eq box5620_10_gram91_checked box5620_10_gram146_checked

def box5620_10_gram0 : Tree 12 := .split 14 0x32612130321072a5a295326121303210326121303210659221303210 7 9 (-116128698489512) box5620_10_gram1 box5620_10_gram90
private theorem box5620_10_gram0_checked : box5620_10_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_start = true :=
  Tree.checkToFrom_split_eq box5620_10_gram0_run box5620_10_gram0_left_eq box5620_10_gram0_right_eq box5620_10_gram1_checked box5620_10_gram90_checked

def box5620_10 : CoherenceTree 12 := .box box5620_10_gram0

theorem box5620_10_checked : box5620_10.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5620_10_gram0)
    box5620_10_start_eq box5620_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
