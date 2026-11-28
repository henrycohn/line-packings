module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.box29715_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.box29715_14_gram30

/-! # Gram checks for row 29715 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29715_14_gram0 : Tree 12 := .split 2 0x43919486 2 4 (-107736823940160) box29715_14_gram1 box29715_14_gram30
private theorem box29715_14_gram0_checked : box29715_14_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_start = true :=
  Tree.checkToFrom_split_eq box29715_14_gram0_run box29715_14_gram0_left_eq box29715_14_gram0_right_eq box29715_14_gram1_checked box29715_14_gram30_checked

def box29715_14 : CoherenceTree 12 := .box box29715_14_gram0

theorem box29715_14_checked : box29715_14.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29715_14_gram0)
    box29715_14_start_eq box29715_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
