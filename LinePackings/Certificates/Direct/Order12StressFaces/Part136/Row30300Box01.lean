module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.box30300_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.box30300_1_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.box30300_1_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.box30300_1_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.box30300_1_gram96

/-! # Gram checks for row 30300 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_1_gram1 : Tree 12 := .split 0 0x0 5 6 (104856942486389) box30300_1_gram2 box30300_1_gram37
private theorem box30300_1_gram1_checked : box30300_1_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram1_run box30300_1_gram1_left_eq box30300_1_gram1_right_eq box30300_1_gram2_checked box30300_1_gram37_checked

def box30300_1_gram65 : Tree 12 := .split 3 0x904140515486 4 5 (146671684080252) box30300_1_gram66 box30300_1_gram91
private theorem box30300_1_gram65_checked : box30300_1_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram65_run box30300_1_gram65_left_eq box30300_1_gram65_right_eq box30300_1_gram66_checked box30300_1_gram91_checked

def box30300_1_gram64 : Tree 12 := .split 5 0xa0525320a25450425041 5 6 (77666886971908) box30300_1_gram65 box30300_1_gram96
private theorem box30300_1_gram64_checked : box30300_1_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram64_run box30300_1_gram64_left_eq box30300_1_gram64_right_eq box30300_1_gram65_checked box30300_1_gram96_checked

def box30300_1_gram0 : Tree 12 := .split 6 0x6032326096b8b49893429042 4 5 (109603744591009) box30300_1_gram1 box30300_1_gram64
private theorem box30300_1_gram0_checked : box30300_1_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_start = true :=
  Tree.checkToFrom_split_eq box30300_1_gram0_run box30300_1_gram0_left_eq box30300_1_gram0_right_eq box30300_1_gram1_checked box30300_1_gram64_checked

def box30300_1 : CoherenceTree 12 := .box box30300_1_gram0

theorem box30300_1_checked : box30300_1.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30300_1_gram0)
    box30300_1_start_eq box30300_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
