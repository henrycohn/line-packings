module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.box27654_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.box27654_6_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.box27654_6_gram48

/-! # Gram checks for row 27654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_6_gram1 : Tree 12 := .split 1 0x8072 1 7 (-100332104379002) box27654_6_gram2 box27654_6_gram19
private theorem box27654_6_gram1_checked : box27654_6_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram1_run box27654_6_gram1_left_eq box27654_6_gram1_right_eq box27654_6_gram2_checked box27654_6_gram19_checked

def box27654_6_gram0 : Tree 12 := .split 5 0xb5a2a052853143909140 0 7 (114558382313193) box27654_6_gram1 box27654_6_gram48
private theorem box27654_6_gram0_checked : box27654_6_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_start = true :=
  Tree.checkToFrom_split_eq box27654_6_gram0_run box27654_6_gram0_left_eq box27654_6_gram0_right_eq box27654_6_gram1_checked box27654_6_gram48_checked

def box27654_6 : CoherenceTree 12 := .box box27654_6_gram0

theorem box27654_6_checked : box27654_6.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27654_6_gram0)
    box27654_6_start_eq box27654_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
