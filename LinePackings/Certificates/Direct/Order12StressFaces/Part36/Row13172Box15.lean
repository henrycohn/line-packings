module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15.box13172_15_gram134

/-! # Gram checks for row 13172 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13172_15_gram34 : Tree 12 := .split 15 0xb3a7b740b043b3a8a8b3b3a8b3a78740a873847384708740704390414031 3 10 (-119519207845626) box13172_15_gram35 box13172_15_gram48
private theorem box13172_15_gram34_checked : box13172_15_gram34.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram34_run box13172_15_gram34_left_eq box13172_15_gram34_right_eq box13172_15_gram35_checked box13172_15_gram48_checked

def box13172_15_gram33 : Tree 12 := .split 0 0x0 3 4 (88633859279817) box13172_15_gram34 box13172_15_gram63
private theorem box13172_15_gram33_checked : box13172_15_gram33.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram33_run box13172_15_gram33_left_eq box13172_15_gram33_right_eq box13172_15_gram34_checked box13172_15_gram63_checked

def box13172_15_gram88 : Tree 12 := .split 35 0xb74086b9b3a786b387a3b043b341b740b14063b993b890b8b3a7a8b3b043b341b740b140b3a7b043b740b3a8b0a8a8b3b043b3a8b3a7a873b7408740a0737043b04190414031 3 10 (-104489266211657) box13172_15_gram89 box13172_15_gram96
private theorem box13172_15_gram88_checked : box13172_15_gram88.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram88_run box13172_15_gram88_left_eq box13172_15_gram88_right_eq box13172_15_gram89_checked box13172_15_gram96_checked

def box13172_15_gram87 : Tree 12 := .split 2 0xa8b3b3a4 3 4 (98426773834186) box13172_15_gram88 box13172_15_gram105
private theorem box13172_15_gram87_checked : box13172_15_gram87.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram87_run box13172_15_gram87_left_eq box13172_15_gram87_right_eq box13172_15_gram88_checked box13172_15_gram105_checked

def box13172_15_gram108 : Tree 12 := .split 9 0xa8b3b3a8a8b3b3a7a873b7408740b0a4a031 3 4 (98426773834186) box13172_15_gram109 box13172_15_gram114
private theorem box13172_15_gram108_checked : box13172_15_gram108.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram108_run box13172_15_gram108_left_eq box13172_15_gram108_right_eq box13172_15_gram109_checked box13172_15_gram114_checked

def box13172_15_gram86 : Tree 12 := .split 2 0x70434031 3 10 (-99479285667001) box13172_15_gram87 box13172_15_gram108
private theorem box13172_15_gram86_checked : box13172_15_gram86.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram86_run box13172_15_gram86_left_eq box13172_15_gram86_right_eq box13172_15_gram87_checked box13172_15_gram108_checked

def box13172_15_gram72 : Tree 12 := .split 0 0x0 3 4 (88633859279817) box13172_15_gram73 box13172_15_gram86
private theorem box13172_15_gram72_checked : box13172_15_gram72.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram72_run box13172_15_gram72_left_eq box13172_15_gram72_right_eq box13172_15_gram73_checked box13172_15_gram86_checked

def box13172_15_gram32 : Tree 12 := .split 2 0xa0414031 3 10 (-109499246756313) box13172_15_gram33 box13172_15_gram72
private theorem box13172_15_gram32_checked : box13172_15_gram32.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram32_run box13172_15_gram32_left_eq box13172_15_gram32_right_eq box13172_15_gram33_checked box13172_15_gram72_checked

def box13172_15_gram18 : Tree 12 := .split 1 0x63a7 3 4 (69048030171079) box13172_15_gram19 box13172_15_gram32
private theorem box13172_15_gram18_checked : box13172_15_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram18_run box13172_15_gram18_left_eq box13172_15_gram18_right_eq box13172_15_gram19_checked box13172_15_gram32_checked

def box13172_15_gram17 : Tree 12 := .split 1 0x4031 3 10 (-89459324577688) box13172_15_gram18 box13172_15_gram121
private theorem box13172_15_gram17_checked : box13172_15_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box13172_15_gram17_run box13172_15_gram17_left_eq box13172_15_gram17_right_eq box13172_15_gram18_checked box13172_15_gram121_checked

def box13172_15_gram16 : Tree 12 := .split 0 0x0 3 4 (108219688388556) box13172_15_gram17 box13172_15_gram134
private theorem box13172_15_gram16_checked : box13172_15_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13172_15_gram16_run box13172_15_gram16_left_eq box13172_15_gram16_right_eq box13172_15_gram17_checked box13172_15_gram134_checked

def box13172_15_gram0 : Tree 12 := .split 9 0x84b995b842a7a9b6a276b085a574b7a2a372 3 10 (-129539168934938) box13172_15_gram1 box13172_15_gram16
private theorem box13172_15_gram0_checked : box13172_15_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_15_start = true :=
  Tree.checkToFrom_split_eq box13172_15_gram0_run box13172_15_gram0_left_eq box13172_15_gram0_right_eq box13172_15_gram1_checked box13172_15_gram16_checked

def box13172_15 : CoherenceTree 12 := .box box13172_15_gram0

theorem box13172_15_checked : box13172_15.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13172_15_gram0)
    box13172_15_start_eq box13172_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
