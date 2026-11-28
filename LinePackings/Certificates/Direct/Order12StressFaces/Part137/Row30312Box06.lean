module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.box30312_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.box30312_6_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.box30312_6_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.box30312_6_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.box30312_6_gram44

/-! # Gram checks for row 30312 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_6_gram13 : Tree 12 := .split 0 0x0 5 6 (80881927373461) box30312_6_gram14 box30312_6_gram35
private theorem box30312_6_gram13_checked : box30312_6_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram13_run box30312_6_gram13_left_eq box30312_6_gram13_right_eq box30312_6_gram14_checked box30312_6_gram35_checked

def box30312_6_gram3 : Tree 12 := .split 0 0x0 1 6 (-31928216259258) box30312_6_gram4 box30312_6_gram13
private theorem box30312_6_gram3_checked : box30312_6_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram3_run box30312_6_gram3_left_eq box30312_6_gram3_right_eq box30312_6_gram4_checked box30312_6_gram13_checked

def box30312_6_gram1 : Tree 12 := .split 0 0x0 5 11 (-113219021286511) box30312_6_gram2 box30312_6_gram3
private theorem box30312_6_gram1_checked : box30312_6_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram1_run box30312_6_gram1_left_eq box30312_6_gram1_right_eq box30312_6_gram2_checked box30312_6_gram3_checked

def box30312_6_gram0 : Tree 12 := .split 3 0x98a4a4986175 1 6 (45189371920389) box30312_6_gram1 box30312_6_gram44
private theorem box30312_6_gram0_checked : box30312_6_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_start = true :=
  Tree.checkToFrom_split_eq box30312_6_gram0_run box30312_6_gram0_left_eq box30312_6_gram0_right_eq box30312_6_gram1_checked box30312_6_gram44_checked

def box30312_6 : CoherenceTree 12 := .box box30312_6_gram0

theorem box30312_6_checked : box30312_6.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30312_6_gram0)
    box30312_6_start_eq box30312_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
