module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.box27654_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.box27654_11_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.box27654_11_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.box27654_11_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.box27654_11_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.box27654_11_gram72

/-! # Gram checks for row 27654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_11_gram26 : Tree 12 := .split 0 0x0 0 7 (96821848663475) box27654_11_gram27 box27654_11_gram34
private theorem box27654_11_gram26_checked : box27654_11_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram26_run box27654_11_gram26_left_eq box27654_11_gram26_right_eq box27654_11_gram27_checked box27654_11_gram34_checked

def box27654_11_gram25 : Tree 12 := .split 0 0x0 1 7 (-61815291021351) box27654_11_gram26 box27654_11_gram71
private theorem box27654_11_gram25_checked : box27654_11_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram25_run box27654_11_gram25_left_eq box27654_11_gram25_right_eq box27654_11_gram26_checked box27654_11_gram71_checked

def box27654_11_gram23 : Tree 12 := .split 0 0x0 0 7 (75835771240165) box27654_11_gram24 box27654_11_gram25
private theorem box27654_11_gram23_checked : box27654_11_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram23_run box27654_11_gram23_left_eq box27654_11_gram23_right_eq box27654_11_gram24_checked box27654_11_gram25_checked

def box27654_11_gram1 : Tree 12 := .split 1 0x8072 1 7 (-98134611637603) box27654_11_gram2 box27654_11_gram23
private theorem box27654_11_gram1_checked : box27654_11_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram1_run box27654_11_gram1_left_eq box27654_11_gram1_right_eq box27654_11_gram2_checked box27654_11_gram23_checked

def box27654_11_gram0 : Tree 12 := .split 8 0xb5a271827082a152a052853198609140 0 7 (117807926086785) box27654_11_gram1 box27654_11_gram72
private theorem box27654_11_gram0_checked : box27654_11_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_start = true :=
  Tree.checkToFrom_split_eq box27654_11_gram0_run box27654_11_gram0_left_eq box27654_11_gram0_right_eq box27654_11_gram1_checked box27654_11_gram72_checked

def box27654_11 : CoherenceTree 12 := .box box27654_11_gram0

theorem box27654_11_checked : box27654_11.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27654_11_gram0)
    box27654_11_start_eq box27654_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
