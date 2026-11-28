module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.box12184_12_gram92

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_12_gram43 : Tree 12 := .split 0 0x0 0 7 (164106066822922) box12184_12_gram44 box12184_12_gram57
private theorem box12184_12_gram43_checked : box12184_12_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram43_run box12184_12_gram43_left_eq box12184_12_gram43_right_eq box12184_12_gram44_checked box12184_12_gram57_checked

def box12184_12_gram71 : Tree 12 := .split 0 0x0 0 5 (185840251373117) box12184_12_gram72 box12184_12_gram85
private theorem box12184_12_gram71_checked : box12184_12_gram71.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram71_run box12184_12_gram71_left_eq box12184_12_gram71_right_eq box12184_12_gram72_checked box12184_12_gram85_checked

def box12184_12_gram70 : Tree 12 := .split 1 0x6075 0 7 (161756826562011) box12184_12_gram71 box12184_12_gram92
private theorem box12184_12_gram70_checked : box12184_12_gram70.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram70_run box12184_12_gram70_left_eq box12184_12_gram70_right_eq box12184_12_gram71_checked box12184_12_gram92_checked

def box12184_12_gram42 : Tree 12 := .split 0 0x0 0 5 (163089952817594) box12184_12_gram43 box12184_12_gram70
private theorem box12184_12_gram42_checked : box12184_12_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram42_run box12184_12_gram42_left_eq box12184_12_gram42_right_eq box12184_12_gram43_checked box12184_12_gram70_checked

def box12184_12_gram14 : Tree 12 := .split 2 0xa0526052 0 7 (119621583717204) box12184_12_gram15 box12184_12_gram42
private theorem box12184_12_gram14_checked : box12184_12_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram14_run box12184_12_gram14_left_eq box12184_12_gram14_right_eq box12184_12_gram15_checked box12184_12_gram42_checked

def box12184_12_gram0 : Tree 12 := .split 12 0x321021303210213072ba86b953a7a2b582b5b26587a365b2 0 5 (117589355706549) box12184_12_gram1 box12184_12_gram14
private theorem box12184_12_gram0_checked : box12184_12_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_start = true :=
  Tree.checkToFrom_split_eq box12184_12_gram0_run box12184_12_gram0_left_eq box12184_12_gram0_right_eq box12184_12_gram1_checked box12184_12_gram14_checked

def box12184_12 : CoherenceTree 12 := .box box12184_12_gram0

theorem box12184_12_checked : box12184_12.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12184_12_gram0)
    box12184_12_start_eq box12184_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
