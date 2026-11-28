module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.box30300_7_gram116

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30300_7_gram38 : Tree 12 := .split 2 0x21949154 5 6 (84762265434220) box30300_7_gram39 box30300_7_gram48
private theorem box30300_7_gram38_checked : box30300_7_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram38_run box30300_7_gram38_left_eq box30300_7_gram38_right_eq box30300_7_gram39_checked box30300_7_gram48_checked

def box30300_7_gram22 : Tree 12 := .split 0 0x0 4 5 (90745389818228) box30300_7_gram23 box30300_7_gram38
private theorem box30300_7_gram22_checked : box30300_7_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram22_run box30300_7_gram22_left_eq box30300_7_gram22_right_eq box30300_7_gram23_checked box30300_7_gram38_checked

def box30300_7_gram6 : Tree 12 := .split 3 0xb194b4659154 5 6 (63557044113740) box30300_7_gram7 box30300_7_gram22
private theorem box30300_7_gram6_checked : box30300_7_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram6_run box30300_7_gram6_left_eq box30300_7_gram6_right_eq box30300_7_gram7_checked box30300_7_gram22_checked

def box30300_7_gram2 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box30300_7_gram3 box30300_7_gram6
private theorem box30300_7_gram2_checked : box30300_7_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram2_run box30300_7_gram2_left_eq box30300_7_gram2_right_eq box30300_7_gram3_checked box30300_7_gram6_checked

def box30300_7_gram1 : Tree 12 := .split 0 0x0 5 6 (105967486754700) box30300_7_gram2 box30300_7_gram63
private theorem box30300_7_gram1_checked : box30300_7_gram1.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram1_run box30300_7_gram1_left_eq box30300_7_gram1_right_eq box30300_7_gram2_checked box30300_7_gram63_checked

def box30300_7_gram90 : Tree 12 := .split 0 0x0 5 6 (49593646603590) box30300_7_gram91 box30300_7_gram100
private theorem box30300_7_gram90_checked : box30300_7_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram89_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram90_run box30300_7_gram90_left_eq box30300_7_gram90_right_eq box30300_7_gram91_checked box30300_7_gram100_checked

def box30300_7_gram89 : Tree 12 := .split 3 0x314040515486 4 5 (143977201584703) box30300_7_gram90 box30300_7_gram113
private theorem box30300_7_gram89_checked : box30300_7_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram88_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram89_run box30300_7_gram89_left_eq box30300_7_gram89_right_eq box30300_7_gram90_checked box30300_7_gram113_checked

def box30300_7_gram88 : Tree 12 := .split 3 0xa25450425041 5 6 (78040691734400) box30300_7_gram89 box30300_7_gram116
private theorem box30300_7_gram88_checked : box30300_7_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram88_run box30300_7_gram88_left_eq box30300_7_gram88_right_eq box30300_7_gram89_checked box30300_7_gram116_checked

def box30300_7_gram0 : Tree 12 := .split 5 0x532060323260603296b8 4 5 (113944985933378) box30300_7_gram1 box30300_7_gram88
private theorem box30300_7_gram0_checked : box30300_7_gram0.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_start = true :=
  Tree.checkToFrom_split_eq box30300_7_gram0_run box30300_7_gram0_left_eq box30300_7_gram0_right_eq box30300_7_gram1_checked box30300_7_gram88_checked

def box30300_7 : CoherenceTree 12 := .box box30300_7_gram0

theorem box30300_7_checked : box30300_7.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30300Pattern) (s := row30300Orientation.signs) (cuts := row30300Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30300_7_gram0)
    box30300_7_start_eq box30300_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
