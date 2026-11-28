module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.box29715_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12.box29715_12_gram24

/-! # Gram checks for row 29715 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29715_12_gram0 : Tree 12 := .split 3 0x43919486b4a5 2 4 (-108130435028114) box29715_12_gram1 box29715_12_gram24
private theorem box29715_12_gram0_checked : box29715_12_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_12_start = true :=
  Tree.checkToFrom_split_eq box29715_12_gram0_run box29715_12_gram0_left_eq box29715_12_gram0_right_eq box29715_12_gram1_checked box29715_12_gram24_checked

def box29715_12 : CoherenceTree 12 := .box box29715_12_gram0

theorem box29715_12_checked : box29715_12.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29715_12_gram0)
    box29715_12_start_eq box29715_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
