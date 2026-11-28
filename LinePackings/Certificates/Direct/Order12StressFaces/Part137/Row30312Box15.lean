module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.box30312_15_gram58

/-! # Gram checks for row 30312 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_15_gram11 : Tree 12 := .split 2 0xb1a5b195 1 6 (14309946826684) box30312_15_gram12 box30312_15_gram25
private theorem box30312_15_gram11_checked : box30312_15_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram11_run box30312_15_gram11_left_eq box30312_15_gram11_right_eq box30312_15_gram12_checked box30312_15_gram25_checked

def box30312_15_gram10 : Tree 12 := .split 2 0xa062a265 5 11 (-71980063031882) box30312_15_gram11 box30312_15_gram42
private theorem box30312_15_gram10_checked : box30312_15_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram10_run box30312_15_gram10_left_eq box30312_15_gram10_right_eq box30312_15_gram11_checked box30312_15_gram42_checked

def box30312_15_gram9 : Tree 12 := .split 3 0x905160725072 5 6 (83141828312781) box30312_15_gram10 box30312_15_gram43
private theorem box30312_15_gram9_checked : box30312_15_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram9_run box30312_15_gram9_left_eq box30312_15_gram9_right_eq box30312_15_gram10_checked box30312_15_gram43_checked

def box30312_15_gram3 : Tree 12 := .split 0 0x0 1 6 (-18903470040182) box30312_15_gram4 box30312_15_gram9
private theorem box30312_15_gram3_checked : box30312_15_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram3_run box30312_15_gram3_left_eq box30312_15_gram3_right_eq box30312_15_gram4_checked box30312_15_gram9_checked

def box30312_15_gram1 : Tree 12 := .split 0 0x0 5 11 (-114083754110161) box30312_15_gram2 box30312_15_gram3
private theorem box30312_15_gram1_checked : box30312_15_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram1_run box30312_15_gram1_left_eq box30312_15_gram1_right_eq box30312_15_gram2_checked box30312_15_gram3_checked

def box30312_15_gram0 : Tree 12 := .split 4 0xa49898a4a4986175 1 6 (47523363693551) box30312_15_gram1 box30312_15_gram58
private theorem box30312_15_gram0_checked : box30312_15_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_start = true :=
  Tree.checkToFrom_split_eq box30312_15_gram0_run box30312_15_gram0_left_eq box30312_15_gram0_right_eq box30312_15_gram1_checked box30312_15_gram58_checked

def box30312_15 : CoherenceTree 12 := .box box30312_15_gram0

theorem box30312_15_checked : box30312_15.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30312_15_gram0)
    box30312_15_start_eq box30312_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
