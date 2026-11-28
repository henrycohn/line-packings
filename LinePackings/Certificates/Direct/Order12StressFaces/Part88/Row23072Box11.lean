module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.box23072_11_gram72

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_11_gram25 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box23072_11_gram26 box23072_11_gram31
private theorem box23072_11_gram25_checked : box23072_11_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram25_run box23072_11_gram25_left_eq box23072_11_gram25_right_eq box23072_11_gram26_checked box23072_11_gram31_checked

def box23072_11_gram15 : Tree 12 := .split 0 0x0 1 11 (92663385251507) box23072_11_gram16 box23072_11_gram25
private theorem box23072_11_gram15_checked : box23072_11_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram15_run box23072_11_gram15_left_eq box23072_11_gram15_right_eq box23072_11_gram16_checked box23072_11_gram25_checked

def box23072_11_gram13 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box23072_11_gram14 box23072_11_gram15
private theorem box23072_11_gram13_checked : box23072_11_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram13_run box23072_11_gram13_left_eq box23072_11_gram13_right_eq box23072_11_gram14_checked box23072_11_gram15_checked

def box23072_11_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (70274246969371) box23072_11_gram2 box23072_11_gram13
private theorem box23072_11_gram1_checked : box23072_11_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram1_run box23072_11_gram1_left_eq box23072_11_gram1_right_eq box23072_11_gram2_checked box23072_11_gram13_checked

def box23072_11_gram51 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box23072_11_gram52 box23072_11_gram53
private theorem box23072_11_gram51_checked : box23072_11_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram51_run box23072_11_gram51_left_eq box23072_11_gram51_right_eq box23072_11_gram52_checked box23072_11_gram53_checked

def box23072_11_gram50 : Tree 12 := .split 16 0x5021213032102153213032102153213032102153213032102153213032102153 1 11 (159830800097917) box23072_11_gram51 box23072_11_gram72
private theorem box23072_11_gram50_checked : box23072_11_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram50_run box23072_11_gram50_left_eq box23072_11_gram50_right_eq box23072_11_gram51_checked box23072_11_gram72_checked

def box23072_11_gram0 : Tree 12 := .split 10 0x8051502164902130321064a971852153a0623210 1 11 (115052523533644) box23072_11_gram1 box23072_11_gram50
private theorem box23072_11_gram0_checked : box23072_11_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_start = true :=
  Tree.checkToFrom_split_eq box23072_11_gram0_run box23072_11_gram0_left_eq box23072_11_gram0_right_eq box23072_11_gram1_checked box23072_11_gram50_checked

def box23072_11 : CoherenceTree 12 := .box box23072_11_gram0

theorem box23072_11_checked : box23072_11.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23072_11_gram0)
    box23072_11_start_eq box23072_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
