module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.box21980_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.box21980_10_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.box21980_10_gram40

/-! # Gram checks for row 21980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21980_10_gram1 : Tree 12 := .split 10 0x2130321021532130321021532130321021303210 1 2 (86627610976879) box21980_10_gram2 box21980_10_gram19
private theorem box21980_10_gram1_checked : box21980_10_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram1_run box21980_10_gram1_left_eq box21980_10_gram1_right_eq box21980_10_gram2_checked box21980_10_gram19_checked

def box21980_10_gram0 : Tree 12 := .split 2 0x61856581 1 6 (-95354418024099) box21980_10_gram1 box21980_10_gram40
private theorem box21980_10_gram0_checked : box21980_10_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_start = true :=
  Tree.checkToFrom_split_eq box21980_10_gram0_run box21980_10_gram0_left_eq box21980_10_gram0_right_eq box21980_10_gram1_checked box21980_10_gram40_checked

def box21980_10 : CoherenceTree 12 := .box box21980_10_gram0

theorem box21980_10_checked : box21980_10.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21980_10_gram0)
    box21980_10_start_eq box21980_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
