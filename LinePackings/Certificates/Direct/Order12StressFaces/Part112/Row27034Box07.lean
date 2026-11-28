module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram339
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.box27034_7_gram410

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_7_gram3 : Tree 12 := .split 0 0x0 4 6 (-113944985933378) box27034_7_gram4 box27034_7_gram73
private theorem box27034_7_gram3_checked : box27034_7_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram3_run box27034_7_gram3_left_eq box27034_7_gram3_right_eq box27034_7_gram4_checked box27034_7_gram73_checked

def box27034_7_gram1 : Tree 12 := .split 0 0x0 0 11 (-76457802941004) box27034_7_gram2 box27034_7_gram3
private theorem box27034_7_gram1_checked : box27034_7_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram1_run box27034_7_gram1_left_eq box27034_7_gram1_right_eq box27034_7_gram2_checked box27034_7_gram3_checked

def box27034_7_gram205 : Tree 12 := .split 1 0x6120 4 6 (-113944985933378) box27034_7_gram206 box27034_7_gram281
private theorem box27034_7_gram205_checked : box27034_7_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram205_run box27034_7_gram205_left_eq box27034_7_gram205_right_eq box27034_7_gram206_checked box27034_7_gram281_checked

def box27034_7_gram115 : Tree 12 := .split 0 0x0 0 6 (113944985933378) box27034_7_gram116 box27034_7_gram205
private theorem box27034_7_gram115_checked : box27034_7_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram114_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram115_run box27034_7_gram115_left_eq box27034_7_gram115_right_eq box27034_7_gram116_checked box27034_7_gram205_checked

def box27034_7_gram338 : Tree 12 := .split 0 0x0 0 6 (113944985933378) box27034_7_gram339 box27034_7_gram410
private theorem box27034_7_gram338_checked : box27034_7_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram114_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram338_run box27034_7_gram338_left_eq box27034_7_gram338_right_eq box27034_7_gram339_checked box27034_7_gram410_checked

def box27034_7_gram114 : Tree 12 := .split 0 0x0 0 11 (112342979282316) box27034_7_gram115 box27034_7_gram338
private theorem box27034_7_gram114_checked : box27034_7_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram114_run box27034_7_gram114_left_eq box27034_7_gram114_right_eq box27034_7_gram115_checked box27034_7_gram338_checked

def box27034_7_gram0 : Tree 12 := .split 8 0x3210423021303210213032102130b051 0 11 (17942588170656) box27034_7_gram1 box27034_7_gram114
private theorem box27034_7_gram0_checked : box27034_7_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_start = true :=
  Tree.checkToFrom_split_eq box27034_7_gram0_run box27034_7_gram0_left_eq box27034_7_gram0_right_eq box27034_7_gram1_checked box27034_7_gram114_checked

def box27034_7 : CoherenceTree 12 := .box box27034_7_gram0

theorem box27034_7_checked : box27034_7.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27034_7_gram0)
    box27034_7_start_eq box27034_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
