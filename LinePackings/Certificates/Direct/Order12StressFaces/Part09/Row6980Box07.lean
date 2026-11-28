module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.box6980_7_gram52

/-! # Gram checks for row 6980 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_7_gram14 : Tree 12 := .split 2 0x64314031 1 5 (-7402730759645) box6980_7_gram15 box6980_7_gram30
private theorem box6980_7_gram14_checked : box6980_7_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram14_run box6980_7_gram14_left_eq box6980_7_gram14_right_eq box6980_7_gram15_checked box6980_7_gram30_checked

def box6980_7_gram13 : Tree 12 := .split 1 0x5163 3 4 (67263995620296) box6980_7_gram14 box6980_7_gram37
private theorem box6980_7_gram13_checked : box6980_7_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram13_run box6980_7_gram13_left_eq box6980_7_gram13_right_eq box6980_7_gram14_checked box6980_7_gram37_checked

def box6980_7_gram12 : Tree 12 := .split 0 0x0 3 5 (-77767551869463) box6980_7_gram13 box6980_7_gram40
private theorem box6980_7_gram12_checked : box6980_7_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram12_run box6980_7_gram12_left_eq box6980_7_gram12_right_eq box6980_7_gram13_checked box6980_7_gram40_checked

def box6980_7_gram11 : Tree 12 := .split 0 0x0 1 5 (25481699806773) box6980_7_gram12 box6980_7_gram51
private theorem box6980_7_gram11_checked : box6980_7_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram11_run box6980_7_gram11_left_eq box6980_7_gram11_right_eq box6980_7_gram12_checked box6980_7_gram51_checked

def box6980_7_gram10 : Tree 12 := .split 17 0x21303210726132617621213032103261213032103261213032105471326121303210 3 4 (113381389767813) box6980_7_gram11 box6980_7_gram52
private theorem box6980_7_gram10_checked : box6980_7_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_7_gram10_run box6980_7_gram10_left_eq box6980_7_gram10_right_eq box6980_7_gram11_checked box6980_7_gram52_checked

def box6980_7_gram0 : Tree 12 := .split 5 0x9586b083326121303210 1 5 (-37232012768199) box6980_7_gram1 box6980_7_gram10
private theorem box6980_7_gram0_checked : box6980_7_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_start = true :=
  Tree.checkToFrom_split_eq box6980_7_gram0_run box6980_7_gram0_left_eq box6980_7_gram0_right_eq box6980_7_gram1_checked box6980_7_gram10_checked

def box6980_7 : CoherenceTree 12 := .box box6980_7_gram0

theorem box6980_7_checked : box6980_7.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box6980_7_gram0)
    box6980_7_start_eq box6980_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
