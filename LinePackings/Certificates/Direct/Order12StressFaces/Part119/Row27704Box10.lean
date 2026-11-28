module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.box27704_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.box27704_10_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.box27704_10_gram50

/-! # Gram checks for row 27704 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_10_gram1 : Tree 12 := .split 0 0x0 2 3 (89150401939056) box27704_10_gram2 box27704_10_gram39
private theorem box27704_10_gram1_checked : box27704_10_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram1_run box27704_10_gram1_left_eq box27704_10_gram1_right_eq box27704_10_gram2_checked box27704_10_gram39_checked

def box27704_10_gram0 : Tree 12 := .split 5 0x32102130a6b565b3b963 0 8 (118224929257558) box27704_10_gram1 box27704_10_gram50
private theorem box27704_10_gram0_checked : box27704_10_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_start = true :=
  Tree.checkToFrom_split_eq box27704_10_gram0_run box27704_10_gram0_left_eq box27704_10_gram0_right_eq box27704_10_gram1_checked box27704_10_gram50_checked

def box27704_10 : CoherenceTree 12 := .box box27704_10_gram0

theorem box27704_10_checked : box27704_10.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27704_10_gram0)
    box27704_10_start_eq box27704_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
