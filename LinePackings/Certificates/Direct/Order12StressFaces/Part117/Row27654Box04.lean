module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.box27654_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.box27654_4_gram44

/-! # Gram checks for row 27654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_4_gram0 : Tree 12 := .split 5 0xa152a052853143909140 0 7 (112404814258896) box27654_4_gram1 box27654_4_gram44
private theorem box27654_4_gram0_checked : box27654_4_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_start = true :=
  Tree.checkToFrom_split_eq box27654_4_gram0_run box27654_4_gram0_left_eq box27654_4_gram0_right_eq box27654_4_gram1_checked box27654_4_gram44_checked

def box27654_4 : CoherenceTree 12 := .box box27654_4_gram0

theorem box27654_4_checked : box27654_4.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27654_4_gram0)
    box27654_4_start_eq box27654_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
