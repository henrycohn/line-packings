module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.box22007_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.box22007_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.box22007_11_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.box22007_11_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.box22007_11_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box11.box22007_11_gram50

/-! # Gram checks for row 22007 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_11_gram19 : Tree 12 := .split 4 0x6542543243213210 0 7 (188318939649907) box22007_11_gram20 box22007_11_gram29
private theorem box22007_11_gram19_checked : box22007_11_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box22007_11_gram19_run box22007_11_gram19_left_eq box22007_11_gram19_right_eq box22007_11_gram20_checked box22007_11_gram29_checked

def box22007_11_gram38 : Tree 12 := .split 5 0x65425432432121303210 0 7 (188318939649907) box22007_11_gram39 box22007_11_gram50
private theorem box22007_11_gram38_checked : box22007_11_gram38.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box22007_11_gram38_run box22007_11_gram38_left_eq box22007_11_gram38_right_eq box22007_11_gram39_checked box22007_11_gram50_checked

def box22007_11_gram18 : Tree 12 := .split 0 0x0 1 2 (85062988380822) box22007_11_gram19 box22007_11_gram38
private theorem box22007_11_gram18_checked : box22007_11_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_11_gram18_run box22007_11_gram18_left_eq box22007_11_gram18_right_eq box22007_11_gram19_checked box22007_11_gram38_checked

def box22007_11_gram2 : Tree 12 := .split 7 0x2153213032102153213032102153 0 7 (168416765278107) box22007_11_gram3 box22007_11_gram18
private theorem box22007_11_gram2_checked : box22007_11_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_11_gram2_run box22007_11_gram2_left_eq box22007_11_gram2_right_eq box22007_11_gram3_checked box22007_11_gram18_checked

def box22007_11_gram0 : Tree 12 := .split 1 0x8531 0 7 (128612416534508) box22007_11_gram1 box22007_11_gram2
private theorem box22007_11_gram0_checked : box22007_11_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_11_start = true :=
  Tree.checkToFrom_split_eq box22007_11_gram0_run box22007_11_gram0_left_eq box22007_11_gram0_right_eq box22007_11_gram1_checked box22007_11_gram2_checked

def box22007_11 : CoherenceTree 12 := .box box22007_11_gram0

theorem box22007_11_checked : box22007_11.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22007_11_gram0)
    box22007_11_start_eq box22007_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
