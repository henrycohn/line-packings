module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.box26277_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.box26277_13_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.box26277_13_gram28

/-! # Gram checks for row 26277 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_13_gram6 : Tree 12 := .split 0 0x0 0 11 (144954912808009) box26277_13_gram7 box26277_13_gram28
private theorem box26277_13_gram6_checked : box26277_13_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram6_run box26277_13_gram6_left_eq box26277_13_gram6_right_eq box26277_13_gram7_checked box26277_13_gram28_checked

def box26277_13_gram0 : Tree 12 := .split 7 0x50212150b0747153853150215470 0 11 (80949839780446) box26277_13_gram1 box26277_13_gram6
private theorem box26277_13_gram0_checked : box26277_13_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_start = true :=
  Tree.checkToFrom_split_eq box26277_13_gram0_run box26277_13_gram0_left_eq box26277_13_gram0_right_eq box26277_13_gram1_checked box26277_13_gram6_checked

def box26277_13 : CoherenceTree 12 := .box box26277_13_gram0

theorem box26277_13_checked : box26277_13.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26277_13_gram0)
    box26277_13_start_eq box26277_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
