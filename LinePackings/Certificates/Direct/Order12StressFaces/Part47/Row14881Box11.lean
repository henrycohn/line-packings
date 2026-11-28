module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.box14881_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.box14881_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.box14881_11_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.box14881_11_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.box14881_11_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.box14881_11_gram72

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_11_gram27 : Tree 12 := .split 0 0x0 3 11 (-75851772542383) box14881_11_gram28 box14881_11_gram49
private theorem box14881_11_gram27_checked : box14881_11_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram27_run box14881_11_gram27_left_eq box14881_11_gram27_right_eq box14881_11_gram28_checked box14881_11_gram49_checked

def box14881_11_gram26 : Tree 12 := .split 0 0x0 1 11 (131726018455499) box14881_11_gram27 box14881_11_gram72
private theorem box14881_11_gram26_checked : box14881_11_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram26_run box14881_11_gram26_left_eq box14881_11_gram26_right_eq box14881_11_gram27_checked box14881_11_gram72_checked

def box14881_11_gram16 : Tree 12 := .split 0 0x0 3 11 (-93396402134247) box14881_11_gram17 box14881_11_gram26
private theorem box14881_11_gram16_checked : box14881_11_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram16_run box14881_11_gram16_left_eq box14881_11_gram16_right_eq box14881_11_gram17_checked box14881_11_gram26_checked

def box14881_11_gram4 : Tree 12 := .split 1 0x5183 1 11 (101301570918105) box14881_11_gram5 box14881_11_gram16
private theorem box14881_11_gram4_checked : box14881_11_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram4_run box14881_11_gram4_left_eq box14881_11_gram4_right_eq box14881_11_gram5_checked box14881_11_gram16_checked

def box14881_11_gram0 : Tree 12 := .split 18 0xb285321082b5b2852130321082b5b28582b5b285948021303210b09782b5b2754081b041 3 11 (-131671306096734) box14881_11_gram1 box14881_11_gram4
private theorem box14881_11_gram0_checked : box14881_11_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_start = true :=
  Tree.checkToFrom_split_eq box14881_11_gram0_run box14881_11_gram0_left_eq box14881_11_gram0_right_eq box14881_11_gram1_checked box14881_11_gram4_checked

def box14881_11 : CoherenceTree 12 := .box box14881_11_gram0

theorem box14881_11_checked : box14881_11.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box14881_11_gram0)
    box14881_11_start_eq box14881_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
