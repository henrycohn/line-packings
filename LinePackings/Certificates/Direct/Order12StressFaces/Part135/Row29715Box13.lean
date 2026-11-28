module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box13.box29715_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box13.box29715_13_gram26

/-! # Gram checks for row 29715 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29715_13_gram0 : Tree 12 := .split 4 0xb4a573a54381a470 2 4 (-107935241589405) box29715_13_gram1 box29715_13_gram26
private theorem box29715_13_gram0_checked : box29715_13_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_13_start = true :=
  Tree.checkToFrom_split_eq box29715_13_gram0_run box29715_13_gram0_left_eq box29715_13_gram0_right_eq box29715_13_gram1_checked box29715_13_gram26_checked

def box29715_13 : CoherenceTree 12 := .box box29715_13_gram0

theorem box29715_13_checked : box29715_13.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29715_13_gram0)
    box29715_13_start_eq box29715_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
