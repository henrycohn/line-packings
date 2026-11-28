module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.box30312_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.box30312_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.box30312_9_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.box30312_9_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.box30312_9_gram52

/-! # Gram checks for row 30312 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_9_gram13 : Tree 12 := .split 0 0x0 5 6 (82330262335410) box30312_9_gram14 box30312_9_gram37
private theorem box30312_9_gram13_checked : box30312_9_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram13_run box30312_9_gram13_left_eq box30312_9_gram13_right_eq box30312_9_gram14_checked box30312_9_gram37_checked

def box30312_9_gram3 : Tree 12 := .split 0 0x0 1 6 (-26725771377912) box30312_9_gram4 box30312_9_gram13
private theorem box30312_9_gram3_checked : box30312_9_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram3_run box30312_9_gram3_left_eq box30312_9_gram3_right_eq box30312_9_gram4_checked box30312_9_gram13_checked

def box30312_9_gram1 : Tree 12 := .split 0 0x0 5 11 (-113589029769133) box30312_9_gram2 box30312_9_gram3
private theorem box30312_9_gram1_checked : box30312_9_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram1_run box30312_9_gram1_left_eq box30312_9_gram1_right_eq box30312_9_gram2_checked box30312_9_gram3_checked

def box30312_9_gram0 : Tree 12 := .split 3 0xa498617598a4 1 6 (47954925165259) box30312_9_gram1 box30312_9_gram52
private theorem box30312_9_gram0_checked : box30312_9_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_start = true :=
  Tree.checkToFrom_split_eq box30312_9_gram0_run box30312_9_gram0_left_eq box30312_9_gram0_right_eq box30312_9_gram1_checked box30312_9_gram52_checked

def box30312_9 : CoherenceTree 12 := .box box30312_9_gram0

theorem box30312_9_checked : box30312_9.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30312_9_gram0)
    box30312_9_start_eq box30312_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
