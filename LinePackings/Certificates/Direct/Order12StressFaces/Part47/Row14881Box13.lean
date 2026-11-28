module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.box14881_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.box14881_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.box14881_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.box14881_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.box14881_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.box14881_13_gram86

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_13_gram31 : Tree 12 := .split 0 0x0 3 11 (-77611228554257) box14881_13_gram32 box14881_13_gram59
private theorem box14881_13_gram31_checked : box14881_13_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram31_run box14881_13_gram31_left_eq box14881_13_gram31_right_eq box14881_13_gram32_checked box14881_13_gram59_checked

def box14881_13_gram30 : Tree 12 := .split 0 0x0 1 11 (130067968862316) box14881_13_gram31 box14881_13_gram86
private theorem box14881_13_gram30_checked : box14881_13_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram30_run box14881_13_gram30_left_eq box14881_13_gram30_right_eq box14881_13_gram31_checked box14881_13_gram86_checked

def box14881_13_gram22 : Tree 12 := .split 0 0x0 3 11 (-94950363753496) box14881_13_gram23 box14881_13_gram30
private theorem box14881_13_gram22_checked : box14881_13_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram22_run box14881_13_gram22_left_eq box14881_13_gram22_right_eq box14881_13_gram23_checked box14881_13_gram30_checked

def box14881_13_gram4 : Tree 12 := .split 1 0x5183 1 11 (100967502390311) box14881_13_gram5 box14881_13_gram22
private theorem box14881_13_gram4_checked : box14881_13_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram4_run box14881_13_gram4_left_eq box14881_13_gram4_right_eq box14881_13_gram5_checked box14881_13_gram22_checked

def box14881_13_gram0 : Tree 12 := .split 12 0xb2852130321082b5b2852130321082b5b28582b5b0814081 3 11 (-132953571114188) box14881_13_gram1 box14881_13_gram4
private theorem box14881_13_gram0_checked : box14881_13_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_start = true :=
  Tree.checkToFrom_split_eq box14881_13_gram0_run box14881_13_gram0_left_eq box14881_13_gram0_right_eq box14881_13_gram1_checked box14881_13_gram4_checked

def box14881_13 : CoherenceTree 12 := .box box14881_13_gram0

theorem box14881_13_checked : box14881_13.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box14881_13_gram0)
    box14881_13_start_eq box14881_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
