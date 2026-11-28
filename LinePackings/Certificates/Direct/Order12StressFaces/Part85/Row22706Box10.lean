module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10.box22706_10_gram60

/-! # Gram checks for row 22706 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_10_gram6 : Tree 12 := .split 2 0xa751a154 0 5 (188647729160825) box22706_10_gram7 box22706_10_gram10
private theorem box22706_10_gram6_checked : box22706_10_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_10_gram6_run box22706_10_gram6_left_eq box22706_10_gram6_right_eq box22706_10_gram7_checked box22706_10_gram10_checked

def box22706_10_gram5 : Tree 12 := .split 0 0x0 4 5 (94945605382629) box22706_10_gram6 box22706_10_gram23
private theorem box22706_10_gram5_checked : box22706_10_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram5_run box22706_10_gram5_left_eq box22706_10_gram5_right_eq box22706_10_gram6_checked box22706_10_gram23_checked

def box22706_10_gram3 : Tree 12 := .split 2 0xa251a154 0 5 (169443780206877) box22706_10_gram4 box22706_10_gram5
private theorem box22706_10_gram3_checked : box22706_10_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram3_run box22706_10_gram3_left_eq box22706_10_gram3_right_eq box22706_10_gram4_checked box22706_10_gram5_checked

def box22706_10_gram1 : Tree 12 := .split 9 0x321021537532213032102153213032102153 4 5 (72829797055200) box22706_10_gram2 box22706_10_gram3
private theorem box22706_10_gram1_checked : box22706_10_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_10_gram1_run box22706_10_gram1_left_eq box22706_10_gram1_right_eq box22706_10_gram2_checked box22706_10_gram3_checked

def box22706_10_gram39 : Tree 12 := .split 3 0x6490a0514051 4 5 (138791021602545) box22706_10_gram40 box22706_10_gram51
private theorem box22706_10_gram39_checked : box22706_10_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram39_run box22706_10_gram39_left_eq box22706_10_gram39_right_eq box22706_10_gram40_checked box22706_10_gram51_checked

def box22706_10_gram37 : Tree 12 := .split 5 0x9541a34164904375a154 0 5 (169443780206877) box22706_10_gram38 box22706_10_gram39
private theorem box22706_10_gram37_checked : box22706_10_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box22706_10_gram37_run box22706_10_gram37_left_eq box22706_10_gram37_right_eq box22706_10_gram38_checked box22706_10_gram39_checked

def box22706_10_gram36 : Tree 12 := .split 5 0x21303210215332102153 4 5 (160520629495033) box22706_10_gram37 box22706_10_gram60
private theorem box22706_10_gram36_checked : box22706_10_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_10_gram36_run box22706_10_gram36_left_eq box22706_10_gram36_right_eq box22706_10_gram37_checked box22706_10_gram60_checked

def box22706_10_gram0 : Tree 12 := .split 11 0x50315021213032102153857153717351853121303210 4 5 (117061413710058) box22706_10_gram1 box22706_10_gram36
private theorem box22706_10_gram0_checked : box22706_10_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_10_start = true :=
  Tree.checkToFrom_split_eq box22706_10_gram0_run box22706_10_gram0_left_eq box22706_10_gram0_right_eq box22706_10_gram1_checked box22706_10_gram36_checked

def box22706_10 : CoherenceTree 12 := .box box22706_10_gram0

theorem box22706_10_checked : box22706_10.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22706_10_gram0)
    box22706_10_start_eq box22706_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
