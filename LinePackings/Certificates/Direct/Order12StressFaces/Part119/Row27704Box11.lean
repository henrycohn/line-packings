module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.box27704_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.box27704_11_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.box27704_11_gram56

/-! # Gram checks for row 27704 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_11_gram1 : Tree 12 := .split 0 0x0 2 3 (89969325270949) box27704_11_gram2 box27704_11_gram43
private theorem box27704_11_gram1_checked : box27704_11_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram1_run box27704_11_gram1_left_eq box27704_11_gram1_right_eq box27704_11_gram2_checked box27704_11_gram43_checked

def box27704_11_gram0 : Tree 12 := .split 5 0x3210213032102130b963 0 8 (118922601472234) box27704_11_gram1 box27704_11_gram56
private theorem box27704_11_gram0_checked : box27704_11_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_start = true :=
  Tree.checkToFrom_split_eq box27704_11_gram0_run box27704_11_gram0_left_eq box27704_11_gram0_right_eq box27704_11_gram1_checked box27704_11_gram56_checked

def box27704_11 : CoherenceTree 12 := .box box27704_11_gram0

theorem box27704_11_checked : box27704_11.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27704_11_gram0)
    box27704_11_start_eq box27704_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
