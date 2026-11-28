module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.box27654_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.box27654_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.box27654_10_gram62

/-! # Gram checks for row 27654 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_10_gram1 : Tree 12 := .split 0 0x0 1 7 (-98635533798481) box27654_10_gram2 box27654_10_gram23
private theorem box27654_10_gram1_checked : box27654_10_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram1_run box27654_10_gram1_left_eq box27654_10_gram1_right_eq box27654_10_gram2_checked box27654_10_gram23_checked

def box27654_10_gram0 : Tree 12 := .split 7 0x98607182a152a052605285319140 0 7 (117104441560220) box27654_10_gram1 box27654_10_gram62
private theorem box27654_10_gram0_checked : box27654_10_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_start = true :=
  Tree.checkToFrom_split_eq box27654_10_gram0_run box27654_10_gram0_left_eq box27654_10_gram0_right_eq box27654_10_gram1_checked box27654_10_gram62_checked

def box27654_10 : CoherenceTree 12 := .box box27654_10_gram0

theorem box27654_10_checked : box27654_10.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27654_10_gram0)
    box27654_10_start_eq box27654_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
