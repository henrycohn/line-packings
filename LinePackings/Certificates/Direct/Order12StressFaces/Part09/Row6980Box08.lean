module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.box6980_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.box6980_8_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.box6980_8_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.box6980_8_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.box6980_8_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.box6980_8_gram58

/-! # Gram checks for row 6980 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_8_gram13 : Tree 12 := .split 10 0x2170b28672518270217086737063765172515163 3 4 (67859373693954) box6980_8_gram14 box6980_8_gram41
private theorem box6980_8_gram13_checked : box6980_8_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram13_run box6980_8_gram13_left_eq box6980_8_gram13_right_eq box6980_8_gram14_checked box6980_8_gram41_checked

def box6980_8_gram12 : Tree 12 := .split 0 0x0 3 5 (-77811514929605) box6980_8_gram13 box6980_8_gram44
private theorem box6980_8_gram12_checked : box6980_8_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram12_run box6980_8_gram12_left_eq box6980_8_gram12_right_eq box6980_8_gram13_checked box6980_8_gram44_checked

def box6980_8_gram11 : Tree 12 := .split 0 0x0 1 5 (25683039268630) box6980_8_gram12 box6980_8_gram57
private theorem box6980_8_gram11_checked : box6980_8_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram11_run box6980_8_gram11_left_eq box6980_8_gram11_right_eq box6980_8_gram12_checked box6980_8_gram57_checked

def box6980_8_gram10 : Tree 12 := .split 17 0x76212130321072613261213032103261213032103261213032105471326121303210 3 4 (113487712989816) box6980_8_gram11 box6980_8_gram58
private theorem box6980_8_gram10_checked : box6980_8_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram10_run box6980_8_gram10_left_eq box6980_8_gram10_right_eq box6980_8_gram11_checked box6980_8_gram58_checked

def box6980_8_gram0 : Tree 12 := .split 5 0x9586b083326121303210 1 5 (-36605946670154) box6980_8_gram1 box6980_8_gram10
private theorem box6980_8_gram0_checked : box6980_8_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_start = true :=
  Tree.checkToFrom_split_eq box6980_8_gram0_run box6980_8_gram0_left_eq box6980_8_gram0_right_eq box6980_8_gram1_checked box6980_8_gram10_checked

def box6980_8 : CoherenceTree 12 := .box box6980_8_gram0

theorem box6980_8_checked : box6980_8.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box6980_8_gram0)
    box6980_8_start_eq box6980_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
