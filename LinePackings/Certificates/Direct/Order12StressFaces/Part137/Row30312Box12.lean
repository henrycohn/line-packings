module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.box30312_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.box30312_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.box30312_12_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.box30312_12_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.box30312_12_gram50

/-! # Gram checks for row 30312 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_12_gram9 : Tree 12 := .split 0 0x0 5 6 (82677061202958) box30312_12_gram10 box30312_12_gram35
private theorem box30312_12_gram9_checked : box30312_12_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram9_run box30312_12_gram9_left_eq box30312_12_gram9_right_eq box30312_12_gram10_checked box30312_12_gram35_checked

def box30312_12_gram3 : Tree 12 := .split 0 0x0 1 6 (-23001097968494) box30312_12_gram4 box30312_12_gram9
private theorem box30312_12_gram3_checked : box30312_12_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram3_run box30312_12_gram3_left_eq box30312_12_gram3_right_eq box30312_12_gram4_checked box30312_12_gram9_checked

def box30312_12_gram1 : Tree 12 := .split 0 0x0 5 11 (-113861550204090) box30312_12_gram2 box30312_12_gram3
private theorem box30312_12_gram1_checked : box30312_12_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram1_run box30312_12_gram1_left_eq box30312_12_gram1_right_eq box30312_12_gram2_checked box30312_12_gram3_checked

def box30312_12_gram0 : Tree 12 := .split 3 0xa49898a4a498 1 6 (47503949846308) box30312_12_gram1 box30312_12_gram50
private theorem box30312_12_gram0_checked : box30312_12_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_start = true :=
  Tree.checkToFrom_split_eq box30312_12_gram0_run box30312_12_gram0_left_eq box30312_12_gram0_right_eq box30312_12_gram1_checked box30312_12_gram50_checked

def box30312_12 : CoherenceTree 12 := .box box30312_12_gram0

theorem box30312_12_checked : box30312_12.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30312_12_gram0)
    box30312_12_start_eq box30312_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
