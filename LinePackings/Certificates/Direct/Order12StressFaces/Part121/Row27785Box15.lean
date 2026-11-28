module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.box27785_15_gram80

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_15_gram42 : Tree 12 := .split 1 0xa784 3 4 (106878883896541) box27785_15_gram43 box27785_15_gram60
private theorem box27785_15_gram42_checked : box27785_15_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram42_run box27785_15_gram42_left_eq box27785_15_gram42_right_eq box27785_15_gram43_checked box27785_15_gram60_checked

def box27785_15_gram24 : Tree 12 := .split 3 0xb493b384b083 4 8 (-89696655934066) box27785_15_gram25 box27785_15_gram42
private theorem box27785_15_gram24_checked : box27785_15_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram24_run box27785_15_gram24_left_eq box27785_15_gram24_right_eq box27785_15_gram25_checked box27785_15_gram42_checked

def box27785_15_gram10 : Tree 12 := .split 1 0xb384 3 4 (88642940384707) box27785_15_gram11 box27785_15_gram24
private theorem box27785_15_gram10_checked : box27785_15_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram10_run box27785_15_gram10_left_eq box27785_15_gram10_right_eq box27785_15_gram11_checked box27785_15_gram24_checked

def box27785_15_gram9 : Tree 12 := .split 0 0x0 4 8 (-69756561273911) box27785_15_gram10 box27785_15_gram79
private theorem box27785_15_gram9_checked : box27785_15_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram9_run box27785_15_gram9_left_eq box27785_15_gram9_right_eq box27785_15_gram10_checked box27785_15_gram79_checked

def box27785_15_gram8 : Tree 12 := .split 0 0x0 3 4 (125114827408375) box27785_15_gram9 box27785_15_gram80
private theorem box27785_15_gram8_checked : box27785_15_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram8_run box27785_15_gram8_left_eq box27785_15_gram8_right_eq box27785_15_gram9_checked box27785_15_gram80_checked

def box27785_15_gram0 : Tree 12 := .split 8 0x76b2b276843076b26472827143909240 4 8 (-109636750594220) box27785_15_gram1 box27785_15_gram8
private theorem box27785_15_gram0_checked : box27785_15_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_start = true :=
  Tree.checkToFrom_split_eq box27785_15_gram0_run box27785_15_gram0_left_eq box27785_15_gram0_right_eq box27785_15_gram1_checked box27785_15_gram8_checked

def box27785_15 : CoherenceTree 12 := .box box27785_15_gram0

theorem box27785_15_checked : box27785_15.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27785_15_gram0)
    box27785_15_start_eq box27785_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
