module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box10.box21991_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box10.box21991_10_gram4

/-! # Gram checks for row 21991 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21991_10_gram0 : Tree 12 := .split 17 0x8051502121303210718597a32153321097baa5b785b7a58773852153946021303210 0 7 (133722907173547) box21991_10_gram1 box21991_10_gram4
private theorem box21991_10_gram0_checked : box21991_10_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_10_start = true :=
  Tree.checkToFrom_split_eq box21991_10_gram0_run box21991_10_gram0_left_eq box21991_10_gram0_right_eq box21991_10_gram1_checked box21991_10_gram4_checked

def box21991_10 : CoherenceTree 12 := .box box21991_10_gram0

theorem box21991_10_checked : box21991_10.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21991_10_gram0)
    box21991_10_start_eq box21991_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
