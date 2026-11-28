module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.box21932_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.box21932_10_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.box21932_10_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.box21932_10_gram56

/-! # Gram checks for row 21932 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_10_gram15 : Tree 12 := .split 0 0x0 1 2 (84440654735152) box21932_10_gram16 box21932_10_gram37
private theorem box21932_10_gram15_checked : box21932_10_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram15_run box21932_10_gram15_left_eq box21932_10_gram15_right_eq box21932_10_gram16_checked box21932_10_gram37_checked

def box21932_10_gram14 : Tree 12 := .split 0 0x0 2 4 (-65514507941669) box21932_10_gram15 box21932_10_gram56
private theorem box21932_10_gram14_checked : box21932_10_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram14_run box21932_10_gram14_left_eq box21932_10_gram14_right_eq box21932_10_gram15_checked box21932_10_gram56_checked

def box21932_10_gram0 : Tree 12 := .split 3 0x735185319460 2 4 (-106623297019088) box21932_10_gram1 box21932_10_gram14
private theorem box21932_10_gram0_checked : box21932_10_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_start = true :=
  Tree.checkToFrom_split_eq box21932_10_gram0_run box21932_10_gram0_left_eq box21932_10_gram0_right_eq box21932_10_gram1_checked box21932_10_gram14_checked

def box21932_10 : CoherenceTree 12 := .box box21932_10_gram0

theorem box21932_10_checked : box21932_10.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21932_10_gram0)
    box21932_10_start_eq box21932_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
