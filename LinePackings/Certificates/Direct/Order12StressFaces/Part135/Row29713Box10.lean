module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.box29713_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.box29713_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.box29713_10_gram30

/-! # Gram checks for row 29713 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29713_10_gram1 : Tree 12 := .split 0 0x0 5 10 (-97670926705561) box29713_10_gram2 box29713_10_gram11
private theorem box29713_10_gram1_checked : box29713_10_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram1_run box29713_10_gram1_left_eq box29713_10_gram1_right_eq box29713_10_gram2_checked box29713_10_gram11_checked

def box29713_10_gram0 : Tree 12 := .split 5 0xb0a7a8648364b891a470 1 10 (115619683091268) box29713_10_gram1 box29713_10_gram30
private theorem box29713_10_gram0_checked : box29713_10_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_start = true :=
  Tree.checkToFrom_split_eq box29713_10_gram0_run box29713_10_gram0_left_eq box29713_10_gram0_right_eq box29713_10_gram1_checked box29713_10_gram30_checked

def box29713_10 : CoherenceTree 12 := .box box29713_10_gram0

theorem box29713_10_checked : box29713_10.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29713_10_gram0)
    box29713_10_start_eq box29713_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
