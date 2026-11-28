module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.box30312_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.box30312_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.box30312_10_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.box30312_10_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10.box30312_10_gram52

/-! # Gram checks for row 30312 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_10_gram13 : Tree 12 := .split 0 0x0 5 6 (82427964944868) box30312_10_gram14 box30312_10_gram37
private theorem box30312_10_gram13_checked : box30312_10_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram13_run box30312_10_gram13_left_eq box30312_10_gram13_right_eq box30312_10_gram14_checked box30312_10_gram37_checked

def box30312_10_gram3 : Tree 12 := .split 0 0x0 1 6 (-25532274610593) box30312_10_gram4 box30312_10_gram13
private theorem box30312_10_gram3_checked : box30312_10_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_10_gram3_run box30312_10_gram3_left_eq box30312_10_gram3_right_eq box30312_10_gram4_checked box30312_10_gram13_checked

def box30312_10_gram1 : Tree 12 := .split 0 0x0 5 11 (-113685203772149) box30312_10_gram2 box30312_10_gram3
private theorem box30312_10_gram1_checked : box30312_10_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_10_gram1_run box30312_10_gram1_left_eq box30312_10_gram1_right_eq box30312_10_gram2_checked box30312_10_gram3_checked

def box30312_10_gram0 : Tree 12 := .split 7 0xa49898a46120a498617565726072 1 6 (47738156232960) box30312_10_gram1 box30312_10_gram52
private theorem box30312_10_gram0_checked : box30312_10_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_10_start = true :=
  Tree.checkToFrom_split_eq box30312_10_gram0_run box30312_10_gram0_left_eq box30312_10_gram0_right_eq box30312_10_gram1_checked box30312_10_gram52_checked

def box30312_10 : CoherenceTree 12 := .box box30312_10_gram0

theorem box30312_10_checked : box30312_10.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30312_10_gram0)
    box30312_10_start_eq box30312_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
