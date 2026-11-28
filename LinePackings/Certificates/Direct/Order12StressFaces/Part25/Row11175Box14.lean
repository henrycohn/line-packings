module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.box11175_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Box14.box11175_14_gram46

/-! # Gram checks for row 11175 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11175_14_gram0 : Tree 12 := .split 5 0x82b5b28554ba74a97261 3 6 (111162802764817) box11175_14_gram1 box11175_14_gram46
private theorem box11175_14_gram0_checked : box11175_14_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_14_start = true :=
  Tree.checkToFrom_split_eq box11175_14_gram0_run box11175_14_gram0_left_eq box11175_14_gram0_right_eq box11175_14_gram1_checked box11175_14_gram46_checked

def box11175_14 : CoherenceTree 12 := .box box11175_14_gram0

theorem box11175_14_checked : box11175_14.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11175_14_gram0)
    box11175_14_start_eq box11175_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
