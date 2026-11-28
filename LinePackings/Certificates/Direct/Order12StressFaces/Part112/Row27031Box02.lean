module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram399
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.box27031_2_gram434

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_2_gram2 : Tree 12 := .split 0 0x0 0 7 (110324860391599) box27031_2_gram3 box27031_2_gram72
private theorem box27031_2_gram2_checked : box27031_2_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram2_run box27031_2_gram2_left_eq box27031_2_gram2_right_eq box27031_2_gram3_checked box27031_2_gram72_checked

def box27031_2_gram221 : Tree 12 := .split 1 0x7320 4 7 (-110324860391599) box27031_2_gram222 box27031_2_gram303
private theorem box27031_2_gram221_checked : box27031_2_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram221_run box27031_2_gram221_left_eq box27031_2_gram221_right_eq box27031_2_gram222_checked box27031_2_gram303_checked

def box27031_2_gram133 : Tree 12 := .split 0 0x0 0 7 (110324860391599) box27031_2_gram134 box27031_2_gram221
private theorem box27031_2_gram133_checked : box27031_2_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram133_run box27031_2_gram133_left_eq box27031_2_gram133_right_eq box27031_2_gram134_checked box27031_2_gram221_checked

def box27031_2_gram1 : Tree 12 := .split 0 0x0 0 10 (-109508296972831) box27031_2_gram2 box27031_2_gram133
private theorem box27031_2_gram1_checked : box27031_2_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram1_run box27031_2_gram1_left_eq box27031_2_gram1_right_eq box27031_2_gram2_checked box27031_2_gram133_checked

def box27031_2_gram345 : Tree 12 := .split 0 0x0 4 7 (-110324860391599) box27031_2_gram346 box27031_2_gram399
private theorem box27031_2_gram345_checked : box27031_2_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram344_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram345_run box27031_2_gram345_left_eq box27031_2_gram345_right_eq box27031_2_gram346_checked box27031_2_gram399_checked

def box27031_2_gram344 : Tree 12 := .split 0 0x0 0 10 (81267490800132) box27031_2_gram345 box27031_2_gram434
private theorem box27031_2_gram344_checked : box27031_2_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram344_run box27031_2_gram344_left_eq box27031_2_gram344_right_eq box27031_2_gram345_checked box27031_2_gram434_checked

def box27031_2_gram0 : Tree 12 := .split 8 0x21304210321021303210213032102130 0 10 (-14120403086349) box27031_2_gram1 box27031_2_gram344
private theorem box27031_2_gram0_checked : box27031_2_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_start = true :=
  Tree.checkToFrom_split_eq box27031_2_gram0_run box27031_2_gram0_left_eq box27031_2_gram0_right_eq box27031_2_gram1_checked box27031_2_gram344_checked

def box27031_2 : CoherenceTree 12 := .box box27031_2_gram0

theorem box27031_2_checked : box27031_2.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27031_2_gram0)
    box27031_2_start_eq box27031_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
