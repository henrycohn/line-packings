module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.box12134_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.box12134_1_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.box12134_1_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.box12134_1_gram118

/-! # Gram checks for row 12134 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_1_gram1 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box12134_1_gram2 box12134_1_gram39
private theorem box12134_1_gram1_checked : box12134_1_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram1_run box12134_1_gram1_left_eq box12134_1_gram1_right_eq box12134_1_gram2_checked box12134_1_gram39_checked

def box12134_1_gram88 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box12134_1_gram89 box12134_1_gram118
private theorem box12134_1_gram88_checked : box12134_1_gram88.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram88_run box12134_1_gram88_left_eq box12134_1_gram88_right_eq box12134_1_gram89_checked box12134_1_gram118_checked

def box12134_1_gram0 : Tree 12 := .split 10 0x3210213032102130321095b8b76565b221303210 3 9 (109603744591009) box12134_1_gram1 box12134_1_gram88
private theorem box12134_1_gram0_checked : box12134_1_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_start = true :=
  Tree.checkToFrom_split_eq box12134_1_gram0_run box12134_1_gram0_left_eq box12134_1_gram0_right_eq box12134_1_gram1_checked box12134_1_gram88_checked

def box12134_1 : CoherenceTree 12 := .box box12134_1_gram0

theorem box12134_1_checked : box12134_1.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12134_1_gram0)
    box12134_1_start_eq box12134_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
