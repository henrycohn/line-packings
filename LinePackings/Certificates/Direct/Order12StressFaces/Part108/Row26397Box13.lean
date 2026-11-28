module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.box26397_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.box26397_13_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.box26397_13_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.box26397_13_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.box26397_13_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.box26397_13_gram88

/-! # Gram checks for row 26397 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_13_gram26 : Tree 12 := .split 0 0x0 4 7 (-95661427252296) box26397_13_gram27 box26397_13_gram36
private theorem box26397_13_gram26_checked : box26397_13_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram26_run box26397_13_gram26_left_eq box26397_13_gram26_right_eq box26397_13_gram27_checked box26397_13_gram36_checked

def box26397_13_gram24 : Tree 12 := .split 0 0x0 2 4 (-137337993850792) box26397_13_gram25 box26397_13_gram26
private theorem box26397_13_gram24_checked : box26397_13_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram24_run box26397_13_gram24_left_eq box26397_13_gram24_right_eq box26397_13_gram25_checked box26397_13_gram26_checked

def box26397_13_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-73001715535640) box26397_13_gram24 box26397_13_gram51
private theorem box26397_13_gram23_checked : box26397_13_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram23_run box26397_13_gram23_left_eq box26397_13_gram23_right_eq box26397_13_gram24_checked box26397_13_gram51_checked

def box26397_13_gram22 : Tree 12 := .split 0 0x0 2 4 (-105598830467479) box26397_13_gram23 box26397_13_gram88
private theorem box26397_13_gram22_checked : box26397_13_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram22_run box26397_13_gram22_left_eq box26397_13_gram22_right_eq box26397_13_gram23_checked box26397_13_gram88_checked

def box26397_13_gram0 : Tree 12 := .split 12 0x216075a971b882b795a3a793a043904386b1b2615261b061 4 7 (-118321138968951) box26397_13_gram1 box26397_13_gram22
private theorem box26397_13_gram0_checked : box26397_13_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_start = true :=
  Tree.checkToFrom_split_eq box26397_13_gram0_run box26397_13_gram0_left_eq box26397_13_gram0_right_eq box26397_13_gram1_checked box26397_13_gram22_checked

def box26397_13 : CoherenceTree 12 := .box box26397_13_gram0

theorem box26397_13_checked : box26397_13.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26397_13_gram0)
    box26397_13_start_eq box26397_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
