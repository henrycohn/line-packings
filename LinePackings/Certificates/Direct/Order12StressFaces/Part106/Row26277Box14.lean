module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.box26277_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.box26277_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.box26277_14_gram28

/-! # Gram checks for row 26277 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_14_gram6 : Tree 12 := .split 0 0x0 0 11 (146010584020163) box26277_14_gram7 box26277_14_gram28
private theorem box26277_14_gram6_checked : box26277_14_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram6_run box26277_14_gram6_left_eq box26277_14_gram6_right_eq box26277_14_gram7_checked box26277_14_gram28_checked

def box26277_14_gram0 : Tree 12 := .split 7 0x50212150b0747153853150215470 0 11 (82691746297821) box26277_14_gram1 box26277_14_gram6
private theorem box26277_14_gram0_checked : box26277_14_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_start = true :=
  Tree.checkToFrom_split_eq box26277_14_gram0_run box26277_14_gram0_left_eq box26277_14_gram0_right_eq box26277_14_gram1_checked box26277_14_gram6_checked

def box26277_14 : CoherenceTree 12 := .box box26277_14_gram0

theorem box26277_14_checked : box26277_14.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26277_14_gram0)
    box26277_14_start_eq box26277_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
