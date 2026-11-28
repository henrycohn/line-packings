module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.box30312_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.box30312_5_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.box30312_5_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.box30312_5_gram42

/-! # Gram checks for row 30312 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_5_gram3 : Tree 12 := .split 0 0x0 1 6 (-33936100210647) box30312_5_gram4 box30312_5_gram13
private theorem box30312_5_gram3_checked : box30312_5_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram3_run box30312_5_gram3_left_eq box30312_5_gram3_right_eq box30312_5_gram4_checked box30312_5_gram13_checked

def box30312_5_gram1 : Tree 12 := .split 0 0x0 5 11 (-112494026408898) box30312_5_gram2 box30312_5_gram3
private theorem box30312_5_gram1_checked : box30312_5_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram1_run box30312_5_gram1_left_eq box30312_5_gram1_right_eq box30312_5_gram2_checked box30312_5_gram3_checked

def box30312_5_gram0 : Tree 12 := .split 4 0x98a4a49898a46175 1 6 (43664314766877) box30312_5_gram1 box30312_5_gram42
private theorem box30312_5_gram0_checked : box30312_5_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_start = true :=
  Tree.checkToFrom_split_eq box30312_5_gram0_run box30312_5_gram0_left_eq box30312_5_gram0_right_eq box30312_5_gram1_checked box30312_5_gram42_checked

def box30312_5 : CoherenceTree 12 := .box box30312_5_gram0

theorem box30312_5_checked : box30312_5.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30312_5_gram0)
    box30312_5_start_eq box30312_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
