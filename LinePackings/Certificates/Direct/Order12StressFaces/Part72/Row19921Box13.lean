module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.box19921_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.box19921_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.box19921_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.box19921_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.box19921_13_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13.box19921_13_gram46

/-! # Gram checks for row 19921 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19921_13_gram10 : Tree 12 := .split 0 0x0 1 11 (104269197212971) box19921_13_gram11 box19921_13_gram24
private theorem box19921_13_gram10_checked : box19921_13_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram10_run box19921_13_gram10_left_eq box19921_13_gram10_right_eq box19921_13_gram11_checked box19921_13_gram24_checked

def box19921_13_gram4 : Tree 12 := .split 12 0x6152b3a787b3a5b365b2a3b7b3a7a3b7b3a772a3a3b7b073 1 11 (93328210768593) box19921_13_gram5 box19921_13_gram10
private theorem box19921_13_gram4_checked : box19921_13_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram4_run box19921_13_gram4_left_eq box19921_13_gram4_right_eq box19921_13_gram5_checked box19921_13_gram10_checked

def box19921_13_gram3 : Tree 12 := .split 0 0x0 3 11 (-87762685910392) box19921_13_gram4 box19921_13_gram33
private theorem box19921_13_gram3_checked : box19921_13_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_13_gram3_run box19921_13_gram3_left_eq box19921_13_gram3_right_eq box19921_13_gram4_checked box19921_13_gram33_checked

def box19921_13_gram1 : Tree 12 := .split 21 0xa532423150212130321021536152213032102153213032102153213032102130321061b5215321303210 1 11 (71446237879838) box19921_13_gram2 box19921_13_gram3
private theorem box19921_13_gram1_checked : box19921_13_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_13_gram1_run box19921_13_gram1_left_eq box19921_13_gram1_right_eq box19921_13_gram2_checked box19921_13_gram3_checked

def box19921_13_gram0 : Tree 12 := .split 21 0x63b8b3a7b265a3b7b3a7a3b7b3a7215365b2435142517051502121303210b3a821535471325121303210 1 11 (115210183657349) box19921_13_gram1 box19921_13_gram46
private theorem box19921_13_gram0_checked : box19921_13_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_13_start = true :=
  Tree.checkToFrom_split_eq box19921_13_gram0_run box19921_13_gram0_left_eq box19921_13_gram0_right_eq box19921_13_gram1_checked box19921_13_gram46_checked

def box19921_13 : CoherenceTree 12 := .box box19921_13_gram0

theorem box19921_13_checked : box19921_13.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19921_13_gram0)
    box19921_13_start_eq box19921_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
