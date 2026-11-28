module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box14.box23973_14_gram58

/-! # Gram checks for row 23973 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_14_gram21 : Tree 12 := .split 13 0x4253324040514321502121304253324074324051432150212130 0 7 (171795826846253) box23973_14_gram22 box23973_14_gram27
private theorem box23973_14_gram21_checked : box23973_14_gram21.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box23973_14_gram21_run box23973_14_gram21_left_eq box23973_14_gram21_right_eq box23973_14_gram22_checked box23973_14_gram27_checked

def box23973_14_gram11 : Tree 12 := .split 0 0x0 1 2 (83797566482693) box23973_14_gram12 box23973_14_gram21
private theorem box23973_14_gram11_checked : box23973_14_gram11.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box23973_14_gram11_run box23973_14_gram11_left_eq box23973_14_gram11_right_eq box23973_14_gram12_checked box23973_14_gram21_checked

def box23973_14_gram37 : Tree 12 := .split 22 0x32402140b3544253405153214321502132402140b5714051432150212140b781405150212140b72140217120 0 7 (196818223443755) box23973_14_gram38 box23973_14_gram43
private theorem box23973_14_gram37_checked : box23973_14_gram37.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box23973_14_gram37_run box23973_14_gram37_left_eq box23973_14_gram37_right_eq box23973_14_gram38_checked box23973_14_gram43_checked

def box23973_14_gram46 : Tree 12 := .split 0 0x0 0 7 (196818223443755) box23973_14_gram47 box23973_14_gram58
private theorem box23973_14_gram46_checked : box23973_14_gram46.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box23973_14_gram46_run box23973_14_gram46_left_eq box23973_14_gram46_right_eq box23973_14_gram47_checked box23973_14_gram58_checked

def box23973_14_gram36 : Tree 12 := .split 0 0x0 1 2 (83797566482693) box23973_14_gram37 box23973_14_gram46
private theorem box23973_14_gram36_checked : box23973_14_gram36.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box23973_14_gram36_run box23973_14_gram36_left_eq box23973_14_gram36_right_eq box23973_14_gram37_checked box23973_14_gram46_checked

def box23973_14_gram10 : Tree 12 := .split 0 0x0 0 7 (184307025145004) box23973_14_gram11 box23973_14_gram36
private theorem box23973_14_gram10_checked : box23973_14_gram10.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_14_gram10_run box23973_14_gram10_left_eq box23973_14_gram10_right_eq box23973_14_gram11_checked box23973_14_gram36_checked

def box23973_14_gram0 : Tree 12 := .split 20 0x324042534051432150213240213042534321324042534321213032104251b0418531214021303210 0 7 (159284628547503) box23973_14_gram1 box23973_14_gram10
private theorem box23973_14_gram0_checked : box23973_14_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_14_start = true :=
  Tree.checkToFrom_split_eq box23973_14_gram0_run box23973_14_gram0_left_eq box23973_14_gram0_right_eq box23973_14_gram1_checked box23973_14_gram10_checked

def box23973_14 : CoherenceTree 12 := .box box23973_14_gram0

theorem box23973_14_checked : box23973_14.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23973_14_gram0)
    box23973_14_start_eq box23973_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
