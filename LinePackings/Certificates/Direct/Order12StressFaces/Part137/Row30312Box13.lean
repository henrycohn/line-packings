module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13.box30312_13_gram50

/-! # Gram checks for row 30312 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_13_gram11 : Tree 12 := .split 2 0xb1a5b195 1 6 (12897128243637) box30312_13_gram12 box30312_13_gram23
private theorem box30312_13_gram11_checked : box30312_13_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram11_run box30312_13_gram11_left_eq box30312_13_gram11_right_eq box30312_13_gram12_checked box30312_13_gram23_checked

def box30312_13_gram10 : Tree 12 := .split 1 0xa062 5 11 (-70811856537166) box30312_13_gram11 box30312_13_gram34
private theorem box30312_13_gram10_checked : box30312_13_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram10_run box30312_13_gram10_left_eq box30312_13_gram10_right_eq box30312_13_gram11_checked box30312_13_gram34_checked

def box30312_13_gram9 : Tree 12 := .split 1 0x6072 5 6 (82821858900315) box30312_13_gram10 box30312_13_gram35
private theorem box30312_13_gram9_checked : box30312_13_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram9_run box30312_13_gram9_left_eq box30312_13_gram9_right_eq box30312_13_gram10_checked box30312_13_gram35_checked

def box30312_13_gram3 : Tree 12 := .split 0 0x0 1 6 (-21672664925278) box30312_13_gram4 box30312_13_gram9
private theorem box30312_13_gram3_checked : box30312_13_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_13_gram3_run box30312_13_gram3_left_eq box30312_13_gram3_right_eq box30312_13_gram4_checked box30312_13_gram9_checked

def box30312_13_gram1 : Tree 12 := .split 0 0x0 5 11 (-113941420972003) box30312_13_gram2 box30312_13_gram3
private theorem box30312_13_gram1_checked : box30312_13_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_13_gram1_run box30312_13_gram1_left_eq box30312_13_gram1_right_eq box30312_13_gram2_checked box30312_13_gram3_checked

def box30312_13_gram0 : Tree 12 := .split 4 0xa49898a4a4986175 1 6 (47466921412553) box30312_13_gram1 box30312_13_gram50
private theorem box30312_13_gram0_checked : box30312_13_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_13_start = true :=
  Tree.checkToFrom_split_eq box30312_13_gram0_run box30312_13_gram0_left_eq box30312_13_gram0_right_eq box30312_13_gram1_checked box30312_13_gram50_checked

def box30312_13 : CoherenceTree 12 := .box box30312_13_gram0

theorem box30312_13_checked : box30312_13.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30312_13_gram0)
    box30312_13_start_eq box30312_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
