module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.box27970_8_gram96

/-! # Gram checks for row 27970 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_8_gram12 : Tree 12 := .split 1 0x63b9 1 11 (51769382840894) box27970_8_gram13 box27970_8_gram30
private theorem box27970_8_gram12_checked : box27970_8_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram12_run box27970_8_gram12_left_eq box27970_8_gram12_right_eq box27970_8_gram13_checked box27970_8_gram30_checked

def box27970_8_gram2 : Tree 12 := .split 0 0x0 3 11 (-160892363325204) box27970_8_gram3 box27970_8_gram12
private theorem box27970_8_gram2_checked : box27970_8_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram2_run box27970_8_gram2_left_eq box27970_8_gram2_right_eq box27970_8_gram3_checked box27970_8_gram12_checked

def box27970_8_gram1 : Tree 12 := .split 0 0x0 1 11 (81307731283696) box27970_8_gram2 box27970_8_gram45
private theorem box27970_8_gram1_checked : box27970_8_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram1_run box27970_8_gram1_left_eq box27970_8_gram1_right_eq box27970_8_gram2_checked box27970_8_gram45_checked

def box27970_8_gram66 : Tree 12 := .split 0 0x0 3 11 (-91561698861648) box27970_8_gram67 box27970_8_gram82
private theorem box27970_8_gram66_checked : box27970_8_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram66_run box27970_8_gram66_left_eq box27970_8_gram66_right_eq box27970_8_gram67_checked box27970_8_gram82_checked

def box27970_8_gram50 : Tree 12 := .split 0 0x0 1 11 (67768221606021) box27970_8_gram51 box27970_8_gram66
private theorem box27970_8_gram50_checked : box27970_8_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram50_run box27970_8_gram50_left_eq box27970_8_gram50_right_eq box27970_8_gram51_checked box27970_8_gram66_checked

def box27970_8_gram49 : Tree 12 := .split 0 0x0 3 11 (-68451477373796) box27970_8_gram50 box27970_8_gram91
private theorem box27970_8_gram49_checked : box27970_8_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram49_run box27970_8_gram49_left_eq box27970_8_gram49_right_eq box27970_8_gram50_checked box27970_8_gram91_checked

def box27970_8_gram48 : Tree 12 := .split 1 0xb093 1 11 (113305408813951) box27970_8_gram49 box27970_8_gram96
private theorem box27970_8_gram48_checked : box27970_8_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram48_run box27970_8_gram48_left_eq box27970_8_gram48_right_eq box27970_8_gram49_checked box27970_8_gram96_checked

def box27970_8_gram0 : Tree 12 := .split 11 0x32102130321021303210213032102130a09396a5a395 3 11 (-114671920349500) box27970_8_gram1 box27970_8_gram48
private theorem box27970_8_gram0_checked : box27970_8_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_start = true :=
  Tree.checkToFrom_split_eq box27970_8_gram0_run box27970_8_gram0_left_eq box27970_8_gram0_right_eq box27970_8_gram1_checked box27970_8_gram48_checked

def box27970_8 : CoherenceTree 12 := .box box27970_8_gram0

theorem box27970_8_checked : box27970_8.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27970_8_gram0)
    box27970_8_start_eq box27970_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
