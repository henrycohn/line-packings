module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.box27654_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.box27654_7_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.box27654_7_gram60

/-! # Gram checks for row 27654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_7_gram1 : Tree 12 := .split 1 0x8072 1 7 (-99952769029780) box27654_7_gram2 box27654_7_gram21
private theorem box27654_7_gram1_checked : box27654_7_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram1_run box27654_7_gram1_left_eq box27654_7_gram1_right_eq box27654_7_gram2_checked box27654_7_gram21_checked

def box27654_7_gram0 : Tree 12 := .split 7 0x98607082a152a052605285319140 0 7 (115155474970945) box27654_7_gram1 box27654_7_gram60
private theorem box27654_7_gram0_checked : box27654_7_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_start = true :=
  Tree.checkToFrom_split_eq box27654_7_gram0_run box27654_7_gram0_left_eq box27654_7_gram0_right_eq box27654_7_gram1_checked box27654_7_gram60_checked

def box27654_7 : CoherenceTree 12 := .box box27654_7_gram0

theorem box27654_7_checked : box27654_7.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27654_7_gram0)
    box27654_7_start_eq box27654_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
