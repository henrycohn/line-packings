module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.box22839_12_gram88

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_12_gram13 : Tree 12 := .split 0 0x0 4 5 (93522853647653) box22839_12_gram14 box22839_12_gram23
private theorem box22839_12_gram13_checked : box22839_12_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram13_run box22839_12_gram13_left_eq box22839_12_gram13_right_eq box22839_12_gram14_checked box22839_12_gram23_checked

def box22839_12_gram9 : Tree 12 := .split 0 0x0 0 5 (174417470780542) box22839_12_gram10 box22839_12_gram13
private theorem box22839_12_gram9_checked : box22839_12_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram9_run box22839_12_gram9_left_eq box22839_12_gram9_right_eq box22839_12_gram10_checked box22839_12_gram13_checked

def box22839_12_gram1 : Tree 12 := .split 12 0x213032102153213032102153213032102153a74343519541 4 5 (72566108267025) box22839_12_gram2 box22839_12_gram9
private theorem box22839_12_gram1_checked : box22839_12_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram1_run box22839_12_gram1_left_eq box22839_12_gram1_right_eq box22839_12_gram2_checked box22839_12_gram9_checked

def box22839_12_gram51 : Tree 12 := .split 1 0x9140 4 5 (133572881916640) box22839_12_gram52 box22839_12_gram75
private theorem box22839_12_gram51_checked : box22839_12_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram51_run box22839_12_gram51_left_eq box22839_12_gram51_right_eq box22839_12_gram52_checked box22839_12_gram75_checked

def box22839_12_gram47 : Tree 12 := .split 2 0x40519541 0 5 (174417470780542) box22839_12_gram48 box22839_12_gram51
private theorem box22839_12_gram47_checked : box22839_12_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram47_run box22839_12_gram47_left_eq box22839_12_gram47_right_eq box22839_12_gram48_checked box22839_12_gram51_checked

def box22839_12_gram46 : Tree 12 := .split 16 0x4390753240512130321054872153753284302130321021534390213032102153 4 5 (152666164804999) box22839_12_gram47 box22839_12_gram88
private theorem box22839_12_gram46_checked : box22839_12_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram46_run box22839_12_gram46_left_eq box22839_12_gram46_right_eq box22839_12_gram47_checked box22839_12_gram88_checked

def box22839_12_gram0 : Tree 12 := .split 14 0x5031502164902130321064a9b3a92153857153717351325185312130 4 5 (114479599028282) box22839_12_gram1 box22839_12_gram46
private theorem box22839_12_gram0_checked : box22839_12_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_start = true :=
  Tree.checkToFrom_split_eq box22839_12_gram0_run box22839_12_gram0_left_eq box22839_12_gram0_right_eq box22839_12_gram1_checked box22839_12_gram46_checked

def box22839_12 : CoherenceTree 12 := .box box22839_12_gram0

theorem box22839_12_checked : box22839_12.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22839_12_gram0)
    box22839_12_start_eq box22839_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
