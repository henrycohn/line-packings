module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.box11663_15_gram182

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_15_gram105 : Tree 12 := .split 0 0x0 3 11 (97309804089540) box11663_15_gram106 box11663_15_gram123
private theorem box11663_15_gram105_checked : box11663_15_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram105_run box11663_15_gram105_left_eq box11663_15_gram105_right_eq box11663_15_gram106_checked box11663_15_gram123_checked

def box11663_15_gram93 : Tree 12 := .split 1 0x96b8 0 11 (108850583747741) box11663_15_gram94 box11663_15_gram105
private theorem box11663_15_gram93_checked : box11663_15_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram93_run box11663_15_gram93_left_eq box11663_15_gram93_right_eq box11663_15_gram94_checked box11663_15_gram105_checked

def box11663_15_gram92 : Tree 12 := .split 0 0x0 8 11 (-72610256770087) box11663_15_gram93 box11663_15_gram134
private theorem box11663_15_gram92_checked : box11663_15_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram92_run box11663_15_gram92_left_eq box11663_15_gram92_right_eq box11663_15_gram93_checked box11663_15_gram134_checked

def box11663_15_gram62 : Tree 12 := .split 0 0x0 3 11 (74831993377561) box11663_15_gram63 box11663_15_gram92
private theorem box11663_15_gram62_checked : box11663_15_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram62_run box11663_15_gram62_left_eq box11663_15_gram62_right_eq box11663_15_gram63_checked box11663_15_gram92_checked

def box11663_15_gram147 : Tree 12 := .split 0 0x0 3 11 (97309804089540) box11663_15_gram148 box11663_15_gram157
private theorem box11663_15_gram147_checked : box11663_15_gram147.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram146_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram147_run box11663_15_gram147_left_eq box11663_15_gram147_right_eq box11663_15_gram148_checked box11663_15_gram157_checked

def box11663_15_gram146 : Tree 12 := .split 0 0x0 0 11 (176082766348873) box11663_15_gram147 box11663_15_gram168
private theorem box11663_15_gram146_checked : box11663_15_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram145_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram146_run box11663_15_gram146_left_eq box11663_15_gram146_right_eq box11663_15_gram147_checked box11663_15_gram168_checked

def box11663_15_gram145 : Tree 12 := .split 0 0x0 8 11 (-72610256770087) box11663_15_gram146 box11663_15_gram181
private theorem box11663_15_gram145_checked : box11663_15_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram145_run box11663_15_gram145_left_eq box11663_15_gram145_right_eq box11663_15_gram146_checked box11663_15_gram181_checked

def box11663_15_gram135 : Tree 12 := .split 1 0xb230 3 11 (74831993377561) box11663_15_gram136 box11663_15_gram145
private theorem box11663_15_gram135_checked : box11663_15_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram135_run box11663_15_gram135_left_eq box11663_15_gram135_right_eq box11663_15_gram136_checked box11663_15_gram145_checked

def box11663_15_gram61 : Tree 12 := .split 0 0x0 0 11 (142466675048307) box11663_15_gram62 box11663_15_gram135
private theorem box11663_15_gram61_checked : box11663_15_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram61_run box11663_15_gram61_left_eq box11663_15_gram61_right_eq box11663_15_gram62_checked box11663_15_gram135_checked

def box11663_15_gram37 : Tree 12 := .split 0 0x0 8 11 (-115344141586572) box11663_15_gram38 box11663_15_gram61
private theorem box11663_15_gram37_checked : box11663_15_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram37_run box11663_15_gram37_left_eq box11663_15_gram37_right_eq box11663_15_gram38_checked box11663_15_gram61_checked

def box11663_15_gram36 : Tree 12 := .split 0 0x0 3 11 (119787614801520) box11663_15_gram37 box11663_15_gram182
private theorem box11663_15_gram36_checked : box11663_15_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram36_run box11663_15_gram36_left_eq box11663_15_gram36_right_eq box11663_15_gram37_checked box11663_15_gram182_checked

def box11663_15_gram0 : Tree 12 := .split 11 0xa49595a43260b5a9b4a984a9a495b063603240313260 0 11 (75234492447175) box11663_15_gram1 box11663_15_gram36
private theorem box11663_15_gram0_checked : box11663_15_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_start = true :=
  Tree.checkToFrom_split_eq box11663_15_gram0_run box11663_15_gram0_left_eq box11663_15_gram0_right_eq box11663_15_gram1_checked box11663_15_gram36_checked

def box11663_15 : CoherenceTree 12 := .box box11663_15_gram0

theorem box11663_15_checked : box11663_15.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11663_15_gram0)
    box11663_15_start_eq box11663_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
