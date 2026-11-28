module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.box28249_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.box28249_14_gram24

/-! # Gram checks for row 28249 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28249_14_gram0 : Tree 12 := .split 5 0xa083a273904395318230 0 10 (-80453173499403) box28249_14_gram1 box28249_14_gram24
private theorem box28249_14_gram0_checked : box28249_14_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_start = true :=
  Tree.checkToFrom_split_eq box28249_14_gram0_run box28249_14_gram0_left_eq box28249_14_gram0_right_eq box28249_14_gram1_checked box28249_14_gram24_checked

def box28249_14 : CoherenceTree 12 := .box box28249_14_gram0

theorem box28249_14_checked : box28249_14.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28249_14_gram0)
    box28249_14_start_eq box28249_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
