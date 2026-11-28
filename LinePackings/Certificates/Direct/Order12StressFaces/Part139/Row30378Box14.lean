module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14.box30378_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14.box30378_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14.box30378_14_gram20

/-! # Gram checks for row 30378 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_14_gram6 : Tree 12 := .split 6 0x92b696ba96b798a7978398b7 7 8 (154954110179406) box30378_14_gram7 box30378_14_gram20
private theorem box30378_14_gram6_checked : box30378_14_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_14_gram6_run box30378_14_gram6_left_eq box30378_14_gram6_right_eq box30378_14_gram7_checked box30378_14_gram20_checked

def box30378_14_gram0 : Tree 12 := .split 11 0x87ba75b9b7a9a9b798a7ba9797ba87baba97b796b286 7 8 (123453186481597) box30378_14_gram1 box30378_14_gram6
private theorem box30378_14_gram0_checked : box30378_14_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_start = true :=
  Tree.checkToFrom_split_eq box30378_14_gram0_run box30378_14_gram0_left_eq box30378_14_gram0_right_eq box30378_14_gram1_checked box30378_14_gram6_checked

def box30378_14 : CoherenceTree 12 := .box box30378_14_gram0

theorem box30378_14_checked : box30378_14.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30378_14_gram0)
    box30378_14_start_eq box30378_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
