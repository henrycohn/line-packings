module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.box26277_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.box26277_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.box26277_11_gram26

/-! # Gram checks for row 26277 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_11_gram6 : Tree 12 := .split 0 0x0 0 11 (142873896391624) box26277_11_gram7 box26277_11_gram26
private theorem box26277_11_gram6_checked : box26277_11_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram6_run box26277_11_gram6_left_eq box26277_11_gram6_right_eq box26277_11_gram7_checked box26277_11_gram26_checked

def box26277_11_gram0 : Tree 12 := .split 6 0x50212150b074715385315470 0 11 (77526678761541) box26277_11_gram1 box26277_11_gram6
private theorem box26277_11_gram0_checked : box26277_11_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_start = true :=
  Tree.checkToFrom_split_eq box26277_11_gram0_run box26277_11_gram0_left_eq box26277_11_gram0_right_eq box26277_11_gram1_checked box26277_11_gram6_checked

def box26277_11 : CoherenceTree 12 := .box box26277_11_gram0

theorem box26277_11_checked : box26277_11.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26277_11_gram0)
    box26277_11_start_eq box26277_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
