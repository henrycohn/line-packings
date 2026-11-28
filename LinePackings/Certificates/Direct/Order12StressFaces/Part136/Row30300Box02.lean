module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.box30300_2_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.box30300_2_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.box30300_2_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.box30300_2_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.box30300_2_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.box30300_2_gram104

/-! # Gram checks for row 30300 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_2_gram2 : Tree 12 := .split 0 0x0 4 5 (63039195157742) box30300_2_gram3 box30300_2_gram6
private theorem box30300_2_gram2_checked : box30300_2_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram2_run box30300_2_gram2_left_eq box30300_2_gram2_right_eq box30300_2_gram3_checked box30300_2_gram6_checked

def box30300_2_gram1 : Tree 12 := .split 0 0x0 5 6 (105053565890281) box30300_2_gram2 box30300_2_gram45
private theorem box30300_2_gram1_checked : box30300_2_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram1_run box30300_2_gram1_left_eq box30300_2_gram1_right_eq box30300_2_gram2_checked box30300_2_gram45_checked

def box30300_2_gram75 : Tree 12 := .split 3 0x904140515486 4 5 (146236053148046) box30300_2_gram76 box30300_2_gram99
private theorem box30300_2_gram75_checked : box30300_2_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram74_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram75_run box30300_2_gram75_left_eq box30300_2_gram75_right_eq box30300_2_gram76_checked box30300_2_gram99_checked

def box30300_2_gram74 : Tree 12 := .split 5 0xa0525320a25450425041 5 6 (77747045627367) box30300_2_gram75 box30300_2_gram104
private theorem box30300_2_gram74_checked : box30300_2_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram74_run box30300_2_gram74_left_eq box30300_2_gram74_right_eq box30300_2_gram75_checked box30300_2_gram104_checked

def box30300_2_gram0 : Tree 12 := .split 4 0x6032326096b8b498 4 5 (110324860391599) box30300_2_gram1 box30300_2_gram74
private theorem box30300_2_gram0_checked : box30300_2_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_start = true :=
  Tree.checkToFrom_split_eq box30300_2_gram0_run box30300_2_gram0_left_eq box30300_2_gram0_right_eq box30300_2_gram1_checked box30300_2_gram74_checked

def box30300_2 : CoherenceTree 12 := .box box30300_2_gram0

theorem box30300_2_checked : box30300_2.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30300_2_gram0)
    box30300_2_start_eq box30300_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
