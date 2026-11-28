module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.box27704_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.box27704_12_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.box27704_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.box27704_12_gram60

/-! # Gram checks for row 27704 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_12_gram2 : Tree 12 := .split 0 0x0 0 8 (75137100611486) box27704_12_gram3 box27704_12_gram24
private theorem box27704_12_gram2_checked : box27704_12_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram2_run box27704_12_gram2_left_eq box27704_12_gram2_right_eq box27704_12_gram3_checked box27704_12_gram24_checked

def box27704_12_gram1 : Tree 12 := .split 0 0x0 2 3 (90789704913072) box27704_12_gram2 box27704_12_gram45
private theorem box27704_12_gram1_checked : box27704_12_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram1_run box27704_12_gram1_left_eq box27704_12_gram1_right_eq box27704_12_gram2_checked box27704_12_gram45_checked

def box27704_12_gram0 : Tree 12 := .split 5 0x3210213032102130b963 0 8 (119621583717204) box27704_12_gram1 box27704_12_gram60
private theorem box27704_12_gram0_checked : box27704_12_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_start = true :=
  Tree.checkToFrom_split_eq box27704_12_gram0_run box27704_12_gram0_left_eq box27704_12_gram0_right_eq box27704_12_gram1_checked box27704_12_gram60_checked

def box27704_12 : CoherenceTree 12 := .box box27704_12_gram0

theorem box27704_12_checked : box27704_12.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27704_12_gram0)
    box27704_12_start_eq box27704_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
