module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.box11986_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.box11986_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.box11986_10_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.box11986_10_gram38

/-! # Gram checks for row 11986 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11986_10_gram16 : Tree 12 := .split 2 0x50877053 0 10 (135273299994145) box11986_10_gram17 box11986_10_gram38
private theorem box11986_10_gram16_checked : box11986_10_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram16_run box11986_10_gram16_left_eq box11986_10_gram16_right_eq box11986_10_gram17_checked box11986_10_gram38_checked

def box11986_10_gram6 : Tree 12 := .split 0 0x0 0 5 (103428245073392) box11986_10_gram7 box11986_10_gram16
private theorem box11986_10_gram6_checked : box11986_10_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram6_run box11986_10_gram6_left_eq box11986_10_gram6_right_eq box11986_10_gram7_checked box11986_10_gram16_checked

def box11986_10_gram0 : Tree 12 := .split 7 0x21303270b5a8a38551737053b072 0 10 (62694921873517) box11986_10_gram1 box11986_10_gram6
private theorem box11986_10_gram0_checked : box11986_10_gram0.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_start = true :=
  Tree.checkToFrom_split_eq box11986_10_gram0_run box11986_10_gram0_left_eq box11986_10_gram0_right_eq box11986_10_gram1_checked box11986_10_gram6_checked

def box11986_10 : CoherenceTree 12 := .box box11986_10_gram0

theorem box11986_10_checked : box11986_10.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11986Pattern) (s := row11986Orientation.signs) (cuts := row11986Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11986_10_gram0)
    box11986_10_start_eq box11986_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
