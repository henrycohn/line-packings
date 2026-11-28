module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.box27654_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.box27654_3_gram42

/-! # Gram checks for row 27654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_3_gram0 : Tree 12 := .split 6 0x42b7b287a152a05285319140 0 7 (111297902517916) box27654_3_gram1 box27654_3_gram42
private theorem box27654_3_gram0_checked : box27654_3_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_start = true :=
  Tree.checkToFrom_split_eq box27654_3_gram0_run box27654_3_gram0_left_eq box27654_3_gram0_right_eq box27654_3_gram1_checked box27654_3_gram42_checked

def box27654_3 : CoherenceTree 12 := .box box27654_3_gram0

theorem box27654_3_checked : box27654_3.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27654_3_gram0)
    box27654_3_start_eq box27654_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
