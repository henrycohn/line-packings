module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.box26397_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.box26397_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.box26397_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.box26397_14_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.box26397_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.box26397_14_gram90

/-! # Gram checks for row 26397 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_14_gram26 : Tree 12 := .split 0 0x0 4 7 (-96485009565134) box26397_14_gram27 box26397_14_gram36
private theorem box26397_14_gram26_checked : box26397_14_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram26_run box26397_14_gram26_left_eq box26397_14_gram26_right_eq box26397_14_gram27_checked box26397_14_gram36_checked

def box26397_14_gram24 : Tree 12 := .split 1 0xa784 2 4 (-136230447010894) box26397_14_gram25 box26397_14_gram26
private theorem box26397_14_gram24_checked : box26397_14_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram24_run box26397_14_gram24_left_eq box26397_14_gram24_right_eq box26397_14_gram25_checked box26397_14_gram26_checked

def box26397_14_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-73916127129659) box26397_14_gram24 box26397_14_gram51
private theorem box26397_14_gram23_checked : box26397_14_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram23_run box26397_14_gram23_left_eq box26397_14_gram23_right_eq box26397_14_gram24_checked box26397_14_gram51_checked

def box26397_14_gram22 : Tree 12 := .split 0 0x0 2 4 (-105259794800009) box26397_14_gram23 box26397_14_gram90
private theorem box26397_14_gram22_checked : box26397_14_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram22_run box26397_14_gram22_left_eq box26397_14_gram22_right_eq box26397_14_gram23_checked box26397_14_gram90_checked

def box26397_14_gram0 : Tree 12 := .split 12 0x216075a971b8b165a78495a3a043904386b1b2615261b061 4 7 (-119053892000608) box26397_14_gram1 box26397_14_gram22
private theorem box26397_14_gram0_checked : box26397_14_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_start = true :=
  Tree.checkToFrom_split_eq box26397_14_gram0_run box26397_14_gram0_left_eq box26397_14_gram0_right_eq box26397_14_gram1_checked box26397_14_gram22_checked

def box26397_14 : CoherenceTree 12 := .box box26397_14_gram0

theorem box26397_14_checked : box26397_14.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26397_14_gram0)
    box26397_14_start_eq box26397_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
