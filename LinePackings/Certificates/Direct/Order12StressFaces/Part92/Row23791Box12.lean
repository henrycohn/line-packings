module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.box23791_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.box23791_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.box23791_12_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.box23791_12_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.box23791_12_gram54

/-! # Gram checks for row 23791 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_12_gram5 : Tree 12 := .split 0 0x0 1 2 (86989327729276) box23791_12_gram6 box23791_12_gram23
private theorem box23791_12_gram5_checked : box23791_12_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram5_run box23791_12_gram5_left_eq box23791_12_gram5_right_eq box23791_12_gram6_checked box23791_12_gram23_checked

def box23791_12_gram1 : Tree 12 := .split 1 0x2130 0 7 (83379524078154) box23791_12_gram2 box23791_12_gram5
private theorem box23791_12_gram1_checked : box23791_12_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram1_run box23791_12_gram1_left_eq box23791_12_gram1_right_eq box23791_12_gram2_checked box23791_12_gram5_checked

def box23791_12_gram36 : Tree 12 := .split 0 0x0 0 7 (166853525472201) box23791_12_gram37 box23791_12_gram54
private theorem box23791_12_gram36_checked : box23791_12_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram36_run box23791_12_gram36_left_eq box23791_12_gram36_right_eq box23791_12_gram37_checked box23791_12_gram54_checked

def box23791_12_gram0 : Tree 12 := .split 0 0x0 0 7 (125116501015762) box23791_12_gram1 box23791_12_gram36
private theorem box23791_12_gram0_checked : box23791_12_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_start = true :=
  Tree.checkToFrom_split_eq box23791_12_gram0_run box23791_12_gram0_left_eq box23791_12_gram0_right_eq box23791_12_gram1_checked box23791_12_gram36_checked

def box23791_12 : CoherenceTree 12 := .box box23791_12_gram0

theorem box23791_12_checked : box23791_12.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23791_12_gram0)
    box23791_12_start_eq box23791_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
