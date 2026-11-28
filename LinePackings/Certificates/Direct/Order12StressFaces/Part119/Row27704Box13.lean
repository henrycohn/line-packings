module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.box27704_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.box27704_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.box27704_13_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.box27704_13_gram72

/-! # Gram checks for row 27704 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_13_gram2 : Tree 12 := .split 0 0x0 0 8 (76002818065444) box27704_13_gram3 box27704_13_gram24
private theorem box27704_13_gram2_checked : box27704_13_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram2_run box27704_13_gram2_left_eq box27704_13_gram2_right_eq box27704_13_gram3_checked box27704_13_gram24_checked

def box27704_13_gram1 : Tree 12 := .split 0 0x0 2 3 (91611540871397) box27704_13_gram2 box27704_13_gram53
private theorem box27704_13_gram1_checked : box27704_13_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram1_run box27704_13_gram1_left_eq box27704_13_gram1_right_eq box27704_13_gram2_checked box27704_13_gram53_checked

def box27704_13_gram0 : Tree 12 := .split 5 0x32102130b96343813210 0 8 (120321873988820) box27704_13_gram1 box27704_13_gram72
private theorem box27704_13_gram0_checked : box27704_13_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_start = true :=
  Tree.checkToFrom_split_eq box27704_13_gram0_run box27704_13_gram0_left_eq box27704_13_gram0_right_eq box27704_13_gram1_checked box27704_13_gram72_checked

def box27704_13 : CoherenceTree 12 := .box box27704_13_gram0

theorem box27704_13_checked : box27704_13.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27704_13_gram0)
    box27704_13_start_eq box27704_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
