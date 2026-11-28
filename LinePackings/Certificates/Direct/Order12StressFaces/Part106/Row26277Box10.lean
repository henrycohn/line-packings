module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.box26277_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.box26277_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.box26277_10_gram24

/-! # Gram checks for row 26277 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_10_gram6 : Tree 12 := .split 0 0x0 0 11 (141847987221758) box26277_10_gram7 box26277_10_gram24
private theorem box26277_10_gram6_checked : box26277_10_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram6_run box26277_10_gram6_left_eq box26277_10_gram6_right_eq box26277_10_gram7_checked box26277_10_gram24_checked

def box26277_10_gram0 : Tree 12 := .split 6 0xb07471538531502154702150 0 11 (75844296328742) box26277_10_gram1 box26277_10_gram6
private theorem box26277_10_gram0_checked : box26277_10_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_start = true :=
  Tree.checkToFrom_split_eq box26277_10_gram0_run box26277_10_gram0_left_eq box26277_10_gram0_right_eq box26277_10_gram1_checked box26277_10_gram6_checked

def box26277_10 : CoherenceTree 12 := .box box26277_10_gram0

theorem box26277_10_checked : box26277_10.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26277_10_gram0)
    box26277_10_start_eq box26277_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
