module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.box11663_13_gram152

/-! # Gram checks for row 11663 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_13_gram85 : Tree 12 := .split 3 0x90b6603232b0 3 11 (95661427252294) box11663_13_gram86 box11663_13_gram101
private theorem box11663_13_gram85_checked : box11663_13_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram85_run box11663_13_gram85_left_eq box11663_13_gram85_right_eq box11663_13_gram86_checked box11663_13_gram101_checked

def box11663_13_gram73 : Tree 12 := .split 1 0x96b8 0 11 (105525440703540) box11663_13_gram74 box11663_13_gram85
private theorem box11663_13_gram73_checked : box11663_13_gram73.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram73_run box11663_13_gram73_left_eq box11663_13_gram73_right_eq box11663_13_gram74_checked box11663_13_gram85_checked

def box11663_13_gram72 : Tree 12 := .split 0 0x0 8 11 (-71446237879839) box11663_13_gram73 box11663_13_gram114
private theorem box11663_13_gram72_checked : box11663_13_gram72.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram72_run box11663_13_gram72_left_eq box11663_13_gram72_right_eq box11663_13_gram73_checked box11663_13_gram114_checked

def box11663_13_gram52 : Tree 12 := .split 0 0x0 3 11 (73001715535639) box11663_13_gram53 box11663_13_gram72
private theorem box11663_13_gram52_checked : box11663_13_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram52_run box11663_13_gram52_left_eq box11663_13_gram52_right_eq box11663_13_gram53_checked box11663_13_gram72_checked

def box11663_13_gram51 : Tree 12 := .split 0 0x0 0 11 (140003622414218) box11663_13_gram52 box11663_13_gram115
private theorem box11663_13_gram51_checked : box11663_13_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram51_run box11663_13_gram51_left_eq box11663_13_gram51_right_eq box11663_13_gram52_checked box11663_13_gram115_checked

def box11663_13_gram29 : Tree 12 := .split 0 0x0 8 11 (-115210183657350) box11663_13_gram30 box11663_13_gram51
private theorem box11663_13_gram29_checked : box11663_13_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram29_run box11663_13_gram29_left_eq box11663_13_gram29_right_eq box11663_13_gram30_checked box11663_13_gram51_checked

def box11663_13_gram28 : Tree 12 := .split 0 0x0 3 11 (118321138968950) box11663_13_gram29 box11663_13_gram152
private theorem box11663_13_gram28_checked : box11663_13_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram28_run box11663_13_gram28_left_eq box11663_13_gram28_right_eq box11663_13_gram29_checked box11663_13_gram152_checked

def box11663_13_gram0 : Tree 12 := .split 8 0xa49595a43260b4a984a9b06360324031 0 11 (71047258992863) box11663_13_gram1 box11663_13_gram28
private theorem box11663_13_gram0_checked : box11663_13_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_start = true :=
  Tree.checkToFrom_split_eq box11663_13_gram0_run box11663_13_gram0_left_eq box11663_13_gram0_right_eq box11663_13_gram1_checked box11663_13_gram28_checked

def box11663_13 : CoherenceTree 12 := .box box11663_13_gram0

theorem box11663_13_checked : box11663_13.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11663_13_gram0)
    box11663_13_start_eq box11663_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
