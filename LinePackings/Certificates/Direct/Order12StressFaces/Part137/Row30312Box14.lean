module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.box30312_14_gram56

/-! # Gram checks for row 30312 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_14_gram11 : Tree 12 := .split 2 0xb1a5b195 1 6 (13584302543255) box30312_14_gram12 box30312_14_gram25
private theorem box30312_14_gram11_checked : box30312_14_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram11_run box30312_14_gram11_left_eq box30312_14_gram11_right_eq box30312_14_gram12_checked box30312_14_gram25_checked

def box30312_14_gram10 : Tree 12 := .split 14 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a2a062a265 5 11 (-71396953552772) box30312_14_gram11 box30312_14_gram40
private theorem box30312_14_gram10_checked : box30312_14_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram10_run box30312_14_gram10_left_eq box30312_14_gram10_right_eq box30312_14_gram11_checked box30312_14_gram40_checked

def box30312_14_gram9 : Tree 12 := .split 1 0x3270 5 6 (82977267304374) box30312_14_gram10 box30312_14_gram41
private theorem box30312_14_gram9_checked : box30312_14_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram9_run box30312_14_gram9_left_eq box30312_14_gram9_right_eq box30312_14_gram10_checked box30312_14_gram41_checked

def box30312_14_gram3 : Tree 12 := .split 0 0x0 1 6 (-20306189858524) box30312_14_gram4 box30312_14_gram9
private theorem box30312_14_gram3_checked : box30312_14_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram3_run box30312_14_gram3_left_eq box30312_14_gram3_right_eq box30312_14_gram4_checked box30312_14_gram9_checked

def box30312_14_gram1 : Tree 12 := .split 0 0x0 5 11 (-114015544846834) box30312_14_gram2 box30312_14_gram3
private theorem box30312_14_gram1_checked : box30312_14_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_14_gram1_run box30312_14_gram1_left_eq box30312_14_gram1_right_eq box30312_14_gram2_checked box30312_14_gram3_checked

def box30312_14_gram0 : Tree 12 := .split 4 0xa49898a4a4986175 1 6 (47474794945035) box30312_14_gram1 box30312_14_gram56
private theorem box30312_14_gram0_checked : box30312_14_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_start = true :=
  Tree.checkToFrom_split_eq box30312_14_gram0_run box30312_14_gram0_left_eq box30312_14_gram0_right_eq box30312_14_gram1_checked box30312_14_gram56_checked

def box30312_14 : CoherenceTree 12 := .box box30312_14_gram0

theorem box30312_14_checked : box30312_14.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30312_14_gram0)
    box30312_14_start_eq box30312_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
