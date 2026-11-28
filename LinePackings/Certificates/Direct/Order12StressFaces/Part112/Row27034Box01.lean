module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram257
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram299
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.box27034_1_gram368

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_1_gram1 : Tree 12 := .split 0 0x0 0 11 (-82208866651456) box27034_1_gram2 box27034_1_gram7
private theorem box27034_1_gram1_checked : box27034_1_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram1_run box27034_1_gram1_left_eq box27034_1_gram1_right_eq box27034_1_gram2_checked box27034_1_gram7_checked

def box27034_1_gram181 : Tree 12 := .split 1 0x6120 4 6 (-109603744591010) box27034_1_gram182 box27034_1_gram257
private theorem box27034_1_gram181_checked : box27034_1_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram89_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram181_run box27034_1_gram181_left_eq box27034_1_gram181_right_eq box27034_1_gram182_checked box27034_1_gram257_checked

def box27034_1_gram89 : Tree 12 := .split 0 0x0 0 6 (109603744591009) box27034_1_gram90 box27034_1_gram181
private theorem box27034_1_gram89_checked : box27034_1_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram89_run box27034_1_gram89_left_eq box27034_1_gram89_right_eq box27034_1_gram90_checked box27034_1_gram181_checked

def box27034_1_gram298 : Tree 12 := .split 0 0x0 0 6 (109603744591009) box27034_1_gram299 box27034_1_gram368
private theorem box27034_1_gram298_checked : box27034_1_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram298_run box27034_1_gram298_left_eq box27034_1_gram298_right_eq box27034_1_gram299_checked box27034_1_gram368_checked

def box27034_1_gram88 : Tree 12 := .split 0 0x0 0 11 (108948214417767) box27034_1_gram89 box27034_1_gram298
private theorem box27034_1_gram88_checked : box27034_1_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram88_run box27034_1_gram88_left_eq box27034_1_gram88_right_eq box27034_1_gram89_checked box27034_1_gram298_checked

def box27034_1_gram0 : Tree 12 := .split 6 0x421032102130321021303210 0 11 (13369673883156) box27034_1_gram1 box27034_1_gram88
private theorem box27034_1_gram0_checked : box27034_1_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_start = true :=
  Tree.checkToFrom_split_eq box27034_1_gram0_run box27034_1_gram0_left_eq box27034_1_gram0_right_eq box27034_1_gram1_checked box27034_1_gram88_checked

def box27034_1 : CoherenceTree 12 := .box box27034_1_gram0

theorem box27034_1_checked : box27034_1.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27034_1_gram0)
    box27034_1_start_eq box27034_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
