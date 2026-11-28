module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.box30373_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.box30373_12_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.box30373_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.box30373_12_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.box30373_12_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12.box30373_12_gram82

/-! # Gram checks for row 30373 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_12_gram51 : Tree 12 := .split 0 0x0 0 9 (188249333941548) box30373_12_gram52 box30373_12_gram61
private theorem box30373_12_gram51_checked : box30373_12_gram51.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box30373_12_gram51_run box30373_12_gram51_left_eq box30373_12_gram51_right_eq box30373_12_gram52_checked box30373_12_gram61_checked

def box30373_12_gram50 : Tree 12 := .split 1 0x9130 0 5 (135929107764639) box30373_12_gram51 box30373_12_gram82
private theorem box30373_12_gram50_checked : box30373_12_gram50.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram50_run box30373_12_gram50_left_eq box30373_12_gram50_right_eq box30373_12_gram51_checked box30373_12_gram82_checked

def box30373_12_gram40 : Tree 12 := .split 3 0x923032707053 0 9 (167908117954456) box30373_12_gram41 box30373_12_gram50
private theorem box30373_12_gram40_checked : box30373_12_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram40_run box30373_12_gram40_left_eq box30373_12_gram40_right_eq box30373_12_gram41_checked box30373_12_gram50_checked

def box30373_12_gram16 : Tree 12 := .split 0 0x0 0 5 (103043178308471) box30373_12_gram17 box30373_12_gram40
private theorem box30373_12_gram16_checked : box30373_12_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_12_gram16_run box30373_12_gram16_left_eq box30373_12_gram16_right_eq box30373_12_gram17_checked box30373_12_gram40_checked

def box30373_12_gram0 : Tree 12 := .split 4 0x95739273a372a072 0 9 (127225685980272) box30373_12_gram1 box30373_12_gram16
private theorem box30373_12_gram0_checked : box30373_12_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_12_start = true :=
  Tree.checkToFrom_split_eq box30373_12_gram0_run box30373_12_gram0_left_eq box30373_12_gram0_right_eq box30373_12_gram1_checked box30373_12_gram16_checked

def box30373_12 : CoherenceTree 12 := .box box30373_12_gram0

theorem box30373_12_checked : box30373_12.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30373_12_gram0)
    box30373_12_start_eq box30373_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
