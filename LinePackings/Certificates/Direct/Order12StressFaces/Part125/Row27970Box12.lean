module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.box27970_12_gram116

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_12_gram10 : Tree 12 := .split 0 0x0 1 11 (53690686005514) box27970_12_gram11 box27970_12_gram32
private theorem box27970_12_gram10_checked : box27970_12_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram10_run box27970_12_gram10_left_eq box27970_12_gram10_right_eq box27970_12_gram11_checked box27970_12_gram32_checked

def box27970_12_gram2 : Tree 12 := .split 0 0x0 3 11 (-163089952817595) box27970_12_gram3 box27970_12_gram10
private theorem box27970_12_gram2_checked : box27970_12_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram2_run box27970_12_gram2_left_eq box27970_12_gram2_right_eq box27970_12_gram3_checked box27970_12_gram10_checked

def box27970_12_gram1 : Tree 12 := .split 1 0xb183 1 11 (80793210526571) box27970_12_gram2 box27970_12_gram47
private theorem box27970_12_gram1_checked : box27970_12_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram1_run box27970_12_gram1_left_eq box27970_12_gram1_right_eq box27970_12_gram2_checked box27970_12_gram47_checked

def box27970_12_gram53 : Tree 12 := .split 0 0x0 3 11 (-94839057151027) box27970_12_gram54 box27970_12_gram69
private theorem box27970_12_gram53_checked : box27970_12_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram53_run box27970_12_gram53_left_eq box27970_12_gram53_right_eq box27970_12_gram54_checked box27970_12_gram69_checked

def box27970_12_gram84 : Tree 12 := .split 1 0xb451 3 11 (-94839057151027) box27970_12_gram85 box27970_12_gram100
private theorem box27970_12_gram84_checked : box27970_12_gram84.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram84_run box27970_12_gram84_left_eq box27970_12_gram84_right_eq box27970_12_gram85_checked box27970_12_gram100_checked

def box27970_12_gram52 : Tree 12 := .split 0 0x0 1 11 (70153573028455) box27970_12_gram53 box27970_12_gram84
private theorem box27970_12_gram52_checked : box27970_12_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram52_run box27970_12_gram52_left_eq box27970_12_gram52_right_eq box27970_12_gram53_checked box27970_12_gram84_checked

def box27970_12_gram51 : Tree 12 := .split 0 0x0 3 11 (-72088758595504) box27970_12_gram52 box27970_12_gram115
private theorem box27970_12_gram51_checked : box27970_12_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram51_run box27970_12_gram51_left_eq box27970_12_gram51_right_eq box27970_12_gram52_checked box27970_12_gram115_checked

def box27970_12_gram50 : Tree 12 := .split 1 0xb093 1 11 (113718984572452) box27970_12_gram51 box27970_12_gram116
private theorem box27970_12_gram50_checked : box27970_12_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram50_run box27970_12_gram50_left_eq box27970_12_gram50_right_eq box27970_12_gram51_checked box27970_12_gram116_checked

def box27970_12_gram0 : Tree 12 := .split 8 0x32102130321021303210213096a5a395 3 11 (-117589355706549) box27970_12_gram1 box27970_12_gram50
private theorem box27970_12_gram0_checked : box27970_12_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_start = true :=
  Tree.checkToFrom_split_eq box27970_12_gram0_run box27970_12_gram0_left_eq box27970_12_gram0_right_eq box27970_12_gram1_checked box27970_12_gram50_checked

def box27970_12 : CoherenceTree 12 := .box box27970_12_gram0

theorem box27970_12_checked : box27970_12.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27970_12_gram0)
    box27970_12_start_eq box27970_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
