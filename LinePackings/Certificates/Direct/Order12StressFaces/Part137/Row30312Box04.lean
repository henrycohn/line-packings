module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.box30312_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.box30312_4_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.box30312_4_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.box30312_4_gram40

/-! # Gram checks for row 30312 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_4_gram3 : Tree 12 := .split 0 0x0 1 6 (-35923817853620) box30312_4_gram4 box30312_4_gram13
private theorem box30312_4_gram3_checked : box30312_4_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram3_run box30312_4_gram3_left_eq box30312_4_gram3_right_eq box30312_4_gram4_checked box30312_4_gram13_checked

def box30312_4_gram1 : Tree 12 := .split 0 0x0 5 11 (-111770001300544) box30312_4_gram2 box30312_4_gram3
private theorem box30312_4_gram1_checked : box30312_4_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram1_run box30312_4_gram1_left_eq box30312_4_gram1_right_eq box30312_4_gram2_checked box30312_4_gram3_checked

def box30312_4_gram0 : Tree 12 := .split 4 0x98a4a49898a46175 1 6 (42152468150693) box30312_4_gram1 box30312_4_gram40
private theorem box30312_4_gram0_checked : box30312_4_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_start = true :=
  Tree.checkToFrom_split_eq box30312_4_gram0_run box30312_4_gram0_left_eq box30312_4_gram0_right_eq box30312_4_gram1_checked box30312_4_gram40_checked

def box30312_4 : CoherenceTree 12 := .box box30312_4_gram0

theorem box30312_4_checked : box30312_4.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30312_4_gram0)
    box30312_4_start_eq box30312_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
