module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box12.box22007_12_gram58

/-! # Gram checks for row 22007 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_12_gram37 : Tree 12 := .split 2 0x50213210 0 7 (198641029464631) box22007_12_gram38 box22007_12_gram43
private theorem box22007_12_gram37_checked : box22007_12_gram37.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram37_run box22007_12_gram37_left_eq box22007_12_gram37_right_eq box22007_12_gram38_checked box22007_12_gram43_checked

def box22007_12_gram35 : Tree 12 := .split 4 0x8632827174207120 1 2 (70784755453705) box22007_12_gram36 box22007_12_gram37
private theorem box22007_12_gram35_checked : box22007_12_gram35.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram35_run box22007_12_gram35_left_eq box22007_12_gram35_right_eq box22007_12_gram36_checked box22007_12_gram37_checked

def box22007_12_gram21 : Tree 12 := .split 13 0x2153532132102153532132102153654254323251532143213210 0 7 (188691509000622) box22007_12_gram22 box22007_12_gram35
private theorem box22007_12_gram21_checked : box22007_12_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box22007_12_gram21_run box22007_12_gram21_left_eq box22007_12_gram21_right_eq box22007_12_gram22_checked box22007_12_gram35_checked

def box22007_12_gram46 : Tree 12 := .split 5 0x65425432432121303210 0 7 (188691509000622) box22007_12_gram47 box22007_12_gram58
private theorem box22007_12_gram46_checked : box22007_12_gram46.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram46_run box22007_12_gram46_left_eq box22007_12_gram46_right_eq box22007_12_gram47_checked box22007_12_gram58_checked

def box22007_12_gram20 : Tree 12 := .split 0 0x0 1 2 (85844007696719) box22007_12_gram21 box22007_12_gram46
private theorem box22007_12_gram20_checked : box22007_12_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram20_run box22007_12_gram20_left_eq box22007_12_gram20_right_eq box22007_12_gram21_checked box22007_12_gram46_checked

def box22007_12_gram2 : Tree 12 := .split 3 0x215321303210 0 7 (168792468072604) box22007_12_gram3 box22007_12_gram20
private theorem box22007_12_gram2_checked : box22007_12_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_12_gram2_run box22007_12_gram2_left_eq box22007_12_gram2_right_eq box22007_12_gram3_checked box22007_12_gram20_checked

def box22007_12_gram0 : Tree 12 := .split 8 0x21532130321021538531946021303210 0 7 (128994386216568) box22007_12_gram1 box22007_12_gram2
private theorem box22007_12_gram0_checked : box22007_12_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_12_start = true :=
  Tree.checkToFrom_split_eq box22007_12_gram0_run box22007_12_gram0_left_eq box22007_12_gram0_right_eq box22007_12_gram1_checked box22007_12_gram2_checked

def box22007_12 : CoherenceTree 12 := .box box22007_12_gram0

theorem box22007_12_checked : box22007_12.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22007_12_gram0)
    box22007_12_start_eq box22007_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
