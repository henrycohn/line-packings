module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.box30312_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.box30312_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.box30312_7_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.box30312_7_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.box30312_7_gram44

/-! # Gram checks for row 30312 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_7_gram13 : Tree 12 := .split 0 0x0 5 6 (81410422057933) box30312_7_gram14 box30312_7_gram35
private theorem box30312_7_gram13_checked : box30312_7_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram13_run box30312_7_gram13_left_eq box30312_7_gram13_right_eq box30312_7_gram14_checked box30312_7_gram35_checked

def box30312_7_gram3 : Tree 12 := .split 0 0x0 1 6 (-30144515629105) box30312_7_gram4 box30312_7_gram13
private theorem box30312_7_gram3_checked : box30312_7_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram3_run box30312_7_gram3_left_eq box30312_7_gram3_right_eq box30312_7_gram4_checked box30312_7_gram13_checked

def box30312_7_gram1 : Tree 12 := .split 0 0x0 5 11 (-113381389767814) box30312_7_gram2 box30312_7_gram3
private theorem box30312_7_gram1_checked : box30312_7_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram1_run box30312_7_gram1_left_eq box30312_7_gram1_right_eq box30312_7_gram2_checked box30312_7_gram3_checked

def box30312_7_gram0 : Tree 12 := .split 4 0x98a4a498617598a4 1 6 (46238502016465) box30312_7_gram1 box30312_7_gram44
private theorem box30312_7_gram0_checked : box30312_7_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_start = true :=
  Tree.checkToFrom_split_eq box30312_7_gram0_run box30312_7_gram0_left_eq box30312_7_gram0_right_eq box30312_7_gram1_checked box30312_7_gram44_checked

def box30312_7 : CoherenceTree 12 := .box box30312_7_gram0

theorem box30312_7_checked : box30312_7.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30312_7_gram0)
    box30312_7_start_eq box30312_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
