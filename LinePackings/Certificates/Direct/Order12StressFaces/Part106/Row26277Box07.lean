module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.box26277_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.box26277_7_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.box26277_7_gram22

/-! # Gram checks for row 26277 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_7_gram6 : Tree 12 := .split 0 0x0 0 11 (138825604107208) box26277_7_gram7 box26277_7_gram22
private theorem box26277_7_gram6_checked : box26277_7_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram6_run box26277_7_gram6_left_eq box26277_7_gram6_right_eq box26277_7_gram7_checked box26277_7_gram22_checked

def box26277_7_gram0 : Tree 12 := .split 5 0x71537032853150212150 0 11 (70907837820441) box26277_7_gram1 box26277_7_gram6
private theorem box26277_7_gram0_checked : box26277_7_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_start = true :=
  Tree.checkToFrom_split_eq box26277_7_gram0_run box26277_7_gram0_left_eq box26277_7_gram0_right_eq box26277_7_gram1_checked box26277_7_gram6_checked

def box26277_7 : CoherenceTree 12 := .box box26277_7_gram0

theorem box26277_7_checked : box26277_7.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26277_7_gram0)
    box26277_7_start_eq box26277_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
