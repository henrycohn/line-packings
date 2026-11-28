module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.box21932_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.box21932_2_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.box21932_2_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.box21932_2_gram44

/-! # Gram checks for row 21932 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_2_gram17 : Tree 12 := .split 0 0x0 1 2 (78145238784534) box21932_2_gram18 box21932_2_gram29
private theorem box21932_2_gram17_checked : box21932_2_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram17_run box21932_2_gram17_left_eq box21932_2_gram17_right_eq box21932_2_gram18_checked box21932_2_gram29_checked

def box21932_2_gram16 : Tree 12 := .split 2 0x21303210 2 4 (-60416858610375) box21932_2_gram17 box21932_2_gram44
private theorem box21932_2_gram16_checked : box21932_2_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram16_run box21932_2_gram16_left_eq box21932_2_gram16_right_eq box21932_2_gram17_checked box21932_2_gram44_checked

def box21932_2_gram0 : Tree 12 := .split 4 0xa064735185319460 2 4 (-105080187296864) box21932_2_gram1 box21932_2_gram16
private theorem box21932_2_gram0_checked : box21932_2_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_start = true :=
  Tree.checkToFrom_split_eq box21932_2_gram0_run box21932_2_gram0_left_eq box21932_2_gram0_right_eq box21932_2_gram1_checked box21932_2_gram16_checked

def box21932_2 : CoherenceTree 12 := .box box21932_2_gram0

theorem box21932_2_checked : box21932_2.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21932_2_gram0)
    box21932_2_start_eq box21932_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
