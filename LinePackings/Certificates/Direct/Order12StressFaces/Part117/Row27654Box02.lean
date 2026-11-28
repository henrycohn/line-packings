module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.box27654_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.box27654_2_gram30

/-! # Gram checks for row 27654 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_2_gram0 : Tree 12 := .split 7 0x42b7b287a152a052853143909140 0 7 (110324860391599) box27654_2_gram1 box27654_2_gram30
private theorem box27654_2_gram0_checked : box27654_2_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_start = true :=
  Tree.checkToFrom_split_eq box27654_2_gram0_run box27654_2_gram0_left_eq box27654_2_gram0_right_eq box27654_2_gram1_checked box27654_2_gram30_checked

def box27654_2 : CoherenceTree 12 := .box box27654_2_gram0

theorem box27654_2_checked : box27654_2.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27654_2_gram0)
    box27654_2_start_eq box27654_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
