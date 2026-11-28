module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.box12184_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.box12184_11_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.box12184_11_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.box12184_11_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.box12184_11_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.box12184_11_gram86

/-! # Gram checks for row 12184 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_11_gram43 : Tree 12 := .split 0 0x0 0 7 (163571857746970) box12184_11_gram44 box12184_11_gram53
private theorem box12184_11_gram43_checked : box12184_11_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram43_run box12184_11_gram43_left_eq box12184_11_gram43_right_eq box12184_11_gram44_checked box12184_11_gram53_checked

def box12184_11_gram64 : Tree 12 := .split 1 0x6052 0 7 (161796123975441) box12184_11_gram65 box12184_11_gram86
private theorem box12184_11_gram64_checked : box12184_11_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram64_run box12184_11_gram64_left_eq box12184_11_gram64_right_eq box12184_11_gram65_checked box12184_11_gram86_checked

def box12184_11_gram42 : Tree 12 := .split 0 0x0 0 5 (162539828117554) box12184_11_gram43 box12184_11_gram64
private theorem box12184_11_gram42_checked : box12184_11_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram42_run box12184_11_gram42_left_eq box12184_11_gram42_right_eq box12184_11_gram43_checked box12184_11_gram64_checked

def box12184_11_gram14 : Tree 12 := .split 2 0xa0526052 0 7 (118922601472234) box12184_11_gram15 box12184_11_gram42
private theorem box12184_11_gram14_checked : box12184_11_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram14_run box12184_11_gram14_left_eq box12184_11_gram14_right_eq box12184_11_gram15_checked box12184_11_gram42_checked

def box12184_11_gram0 : Tree 12 := .split 12 0x2130321021303210213065b272ba86b953a7a2b582b587a3 0 5 (116858542213402) box12184_11_gram1 box12184_11_gram14
private theorem box12184_11_gram0_checked : box12184_11_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_start = true :=
  Tree.checkToFrom_split_eq box12184_11_gram0_run box12184_11_gram0_left_eq box12184_11_gram0_right_eq box12184_11_gram1_checked box12184_11_gram14_checked

def box12184_11 : CoherenceTree 12 := .box box12184_11_gram0

theorem box12184_11_checked : box12184_11.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12184_11_gram0)
    box12184_11_start_eq box12184_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
