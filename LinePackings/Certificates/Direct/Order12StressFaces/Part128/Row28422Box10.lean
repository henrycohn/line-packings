module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.box28422_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.box28422_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.box28422_10_gram26

/-! # Gram checks for row 28422 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28422_10_gram6 : Tree 12 := .split 0 0x0 4 7 (-116128698489512) box28422_10_gram7 box28422_10_gram26
private theorem box28422_10_gram6_checked : box28422_10_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram6_run box28422_10_gram6_left_eq box28422_10_gram6_right_eq box28422_10_gram7_checked box28422_10_gram26_checked

def box28422_10_gram0 : Tree 12 := .split 8 0x54a3a153a053a0439043953121303210 0 7 (116128698489512) box28422_10_gram1 box28422_10_gram6
private theorem box28422_10_gram0_checked : box28422_10_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_start = true :=
  Tree.checkToFrom_split_eq box28422_10_gram0_run box28422_10_gram0_left_eq box28422_10_gram0_right_eq box28422_10_gram1_checked box28422_10_gram6_checked

def box28422_10 : CoherenceTree 12 := .box box28422_10_gram0

theorem box28422_10_checked : box28422_10.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box28422_10_gram0)
    box28422_10_start_eq box28422_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
