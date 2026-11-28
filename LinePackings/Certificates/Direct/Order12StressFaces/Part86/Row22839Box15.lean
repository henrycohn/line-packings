module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.box22839_15_gram112

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_15_gram11 : Tree 12 := .split 0 0x0 4 5 (91315047063974) box22839_15_gram12 box22839_15_gram23
private theorem box22839_15_gram11_checked : box22839_15_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram11_run box22839_15_gram11_left_eq box22839_15_gram11_right_eq box22839_15_gram12_checked box22839_15_gram23_checked

def box22839_15_gram7 : Tree 12 := .split 0 0x0 0 5 (181427897104867) box22839_15_gram8 box22839_15_gram11
private theorem box22839_15_gram7_checked : box22839_15_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram7_run box22839_15_gram7_left_eq box22839_15_gram7_right_eq box22839_15_gram8_checked box22839_15_gram11_checked

def box22839_15_gram1 : Tree 12 := .split 11 0x21303210a5872153213032102153a743435195413210 4 5 (72127992568280) box22839_15_gram2 box22839_15_gram7
private theorem box22839_15_gram1_checked : box22839_15_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram1_run box22839_15_gram1_left_eq box22839_15_gram1_right_eq box22839_15_gram2_checked box22839_15_gram7_checked

def box22839_15_gram60 : Tree 12 := .split 0 0x0 4 5 (119102371233177) box22839_15_gram61 box22839_15_gram72
private theorem box22839_15_gram60_checked : box22839_15_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram60_run box22839_15_gram60_left_eq box22839_15_gram60_right_eq box22839_15_gram61_checked box22839_15_gram72_checked

def box22839_15_gram48 : Tree 12 := .split 0 0x0 0 5 (195563377377153) box22839_15_gram49 box22839_15_gram60
private theorem box22839_15_gram48_checked : box22839_15_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram48_run box22839_15_gram48_left_eq box22839_15_gram48_right_eq box22839_15_gram49_checked box22839_15_gram60_checked

def box22839_15_gram87 : Tree 12 := .split 0 0x0 0 5 (195563377377153) box22839_15_gram88 box22839_15_gram97
private theorem box22839_15_gram87_checked : box22839_15_gram87.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram87_run box22839_15_gram87_left_eq box22839_15_gram87_right_eq box22839_15_gram88_checked box22839_15_gram97_checked

def box22839_15_gram47 : Tree 12 := .split 0 0x0 4 5 (127702640906686) box22839_15_gram48 box22839_15_gram87
private theorem box22839_15_gram47_checked : box22839_15_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram47_run box22839_15_gram47_left_eq box22839_15_gram47_right_eq box22839_15_gram48_checked box22839_15_gram87_checked

def box22839_15_gram43 : Tree 12 := .split 3 0x649040519541 0 5 (181427897104867) box22839_15_gram44 box22839_15_gram47
private theorem box22839_15_gram43_checked : box22839_15_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram43_run box22839_15_gram43_left_eq box22839_15_gram43_right_eq box22839_15_gram44_checked box22839_15_gram47_checked

def box22839_15_gram42 : Tree 12 := .split 6 0x437575323210215321303210 4 5 (144903180253703) box22839_15_gram43 box22839_15_gram112
private theorem box22839_15_gram42_checked : box22839_15_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram42_run box22839_15_gram42_left_eq box22839_15_gram42_right_eq box22839_15_gram43_checked box22839_15_gram112_checked

def box22839_15_gram0 : Tree 12 := .split 13 0x503150212130321064a9b3a9a093215385715371735185312130 4 5 (110502101559669) box22839_15_gram1 box22839_15_gram42
private theorem box22839_15_gram0_checked : box22839_15_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_start = true :=
  Tree.checkToFrom_split_eq box22839_15_gram0_run box22839_15_gram0_left_eq box22839_15_gram0_right_eq box22839_15_gram1_checked box22839_15_gram42_checked

def box22839_15 : CoherenceTree 12 := .box box22839_15_gram0

theorem box22839_15_checked : box22839_15.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22839_15_gram0)
    box22839_15_start_eq box22839_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
