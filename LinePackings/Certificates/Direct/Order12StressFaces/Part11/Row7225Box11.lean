module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.box7225_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.box7225_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.box7225_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.box7225_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.box7225_11_gram42

/-! # Gram checks for row 7225 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box7225_11_gram24 : Tree 12 := .split 4 0x9073706360525120 3 5 (-71177256309251) box7225_11_gram25 box7225_11_gram42
private theorem box7225_11_gram24_checked : box7225_11_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram24_run box7225_11_gram24_left_eq box7225_11_gram24_right_eq box7225_11_gram25_checked box7225_11_gram42_checked

def box7225_11_gram4 : Tree 12 := .split 0 0x0 0 5 (101850647321353) box7225_11_gram5 box7225_11_gram24
private theorem box7225_11_gram4_checked : box7225_11_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram4_run box7225_11_gram4_left_eq box7225_11_gram4_right_eq box7225_11_gram5_checked box7225_11_gram24_checked

def box7225_11_gram2 : Tree 12 := .split 19 0x2130321072613261a32121303210326121303210326121303210326121303210326121303210 3 10 (-110181551796280) box7225_11_gram3 box7225_11_gram4
private theorem box7225_11_gram2_checked : box7225_11_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram2_run box7225_11_gram2_left_eq box7225_11_gram2_right_eq box7225_11_gram3_checked box7225_11_gram4_checked

def box7225_11_gram0 : Tree 12 := .split 14 0x2130321082656582326140312130321072b6b5869586b28651635062 3 5 (-116858542213403) box7225_11_gram1 box7225_11_gram2
private theorem box7225_11_gram0_checked : box7225_11_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_start = true :=
  Tree.checkToFrom_split_eq box7225_11_gram0_run box7225_11_gram0_left_eq box7225_11_gram0_right_eq box7225_11_gram1_checked box7225_11_gram2_checked

def box7225_11 : CoherenceTree 12 := .box box7225_11_gram0

theorem box7225_11_checked : box7225_11.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box7225_11_gram0)
    box7225_11_start_eq box7225_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
