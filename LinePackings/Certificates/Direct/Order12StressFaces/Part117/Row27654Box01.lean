module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.box27654_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.box27654_1_gram28

/-! # Gram checks for row 27654 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_1_gram0 : Tree 12 := .split 6 0x42b7b287a152a05285319140 0 7 (109603744591009) box27654_1_gram1 box27654_1_gram28
private theorem box27654_1_gram0_checked : box27654_1_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_start = true :=
  Tree.checkToFrom_split_eq box27654_1_gram0_run box27654_1_gram0_left_eq box27654_1_gram0_right_eq box27654_1_gram1_checked box27654_1_gram28_checked

def box27654_1 : CoherenceTree 12 := .box box27654_1_gram0

theorem box27654_1_checked : box27654_1.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27654_1_gram0)
    box27654_1_start_eq box27654_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
