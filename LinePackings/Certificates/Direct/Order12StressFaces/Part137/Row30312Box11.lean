module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11.box30312_11_gram52

/-! # Gram checks for row 30312 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_11_gram13 : Tree 12 := .split 2 0xb1a5b195 1 6 (11651391894638) box30312_11_gram14 box30312_11_gram25
private theorem box30312_11_gram13_checked : box30312_11_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram13_run box30312_11_gram13_left_eq box30312_11_gram13_right_eq box30312_11_gram14_checked box30312_11_gram25_checked

def box30312_11_gram12 : Tree 12 := .split 1 0xa062 5 11 (-69636031779209) box30312_11_gram13 box30312_11_gram36
private theorem box30312_11_gram12_checked : box30312_11_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram12_run box30312_11_gram12_left_eq box30312_11_gram12_right_eq box30312_11_gram13_checked box30312_11_gram36_checked

def box30312_11_gram11 : Tree 12 := .split 1 0x6072 5 6 (82544853069231) box30312_11_gram12 box30312_11_gram37
private theorem box30312_11_gram11_checked : box30312_11_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram11_run box30312_11_gram11_left_eq box30312_11_gram11_right_eq box30312_11_gram12_checked box30312_11_gram37_checked

def box30312_11_gram3 : Tree 12 := .split 0 0x0 1 6 (-24288886638864) box30312_11_gram4 box30312_11_gram11
private theorem box30312_11_gram3_checked : box30312_11_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_11_gram3_run box30312_11_gram3_left_eq box30312_11_gram3_right_eq box30312_11_gram4_checked box30312_11_gram11_checked

def box30312_11_gram1 : Tree 12 := .split 0 0x0 5 11 (-113776093153320) box30312_11_gram2 box30312_11_gram3
private theorem box30312_11_gram1_checked : box30312_11_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_11_gram1_run box30312_11_gram1_left_eq box30312_11_gram1_right_eq box30312_11_gram2_checked box30312_11_gram3_checked

def box30312_11_gram0 : Tree 12 := .split 4 0xa49898a4a4986175 1 6 (47591670428141) box30312_11_gram1 box30312_11_gram52
private theorem box30312_11_gram0_checked : box30312_11_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_11_start = true :=
  Tree.checkToFrom_split_eq box30312_11_gram0_run box30312_11_gram0_left_eq box30312_11_gram0_right_eq box30312_11_gram1_checked box30312_11_gram52_checked

def box30312_11 : CoherenceTree 12 := .box box30312_11_gram0

theorem box30312_11_checked : box30312_11.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30312_11_gram0)
    box30312_11_start_eq box30312_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
