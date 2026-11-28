module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.box27658_0_gram98

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_0_gram2 : Tree 12 := .split 1 0x8271 0 7 (61246738316794) box27658_0_gram3 box27658_0_gram16
private theorem box27658_0_gram2_checked : box27658_0_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram2_run box27658_0_gram2_left_eq box27658_0_gram2_right_eq box27658_0_gram3_checked box27658_0_gram16_checked

def box27658_0_gram46 : Tree 12 := .split 2 0x85415471 0 7 (85065168438236) box27658_0_gram47 box27658_0_gram54
private theorem box27658_0_gram46_checked : box27658_0_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram46_run box27658_0_gram46_left_eq box27658_0_gram46_right_eq box27658_0_gram47_checked box27658_0_gram54_checked

def box27658_0_gram45 : Tree 12 := .split 0 0x0 1 7 (-58946565276177) box27658_0_gram46 box27658_0_gram75
private theorem box27658_0_gram45_checked : box27658_0_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram45_run box27658_0_gram45_left_eq box27658_0_gram45_right_eq box27658_0_gram46_checked box27658_0_gram75_checked

def box27658_0_gram43 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27658_0_gram44 box27658_0_gram45
private theorem box27658_0_gram43_checked : box27658_0_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram43_run box27658_0_gram43_left_eq box27658_0_gram43_right_eq box27658_0_gram44_checked box27658_0_gram45_checked

def box27658_0_gram1 : Tree 12 := .split 0 0x0 1 7 (-104283252478444) box27658_0_gram2 box27658_0_gram43
private theorem box27658_0_gram1_checked : box27658_0_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram1_run box27658_0_gram1_left_eq box27658_0_gram1_right_eq box27658_0_gram2_checked box27658_0_gram43_checked

def box27658_0_gram76 : Tree 12 := .split 1 0x6072 1 7 (-77661377087125) box27658_0_gram77 box27658_0_gram98
private theorem box27658_0_gram76_checked : box27658_0_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram76_run box27658_0_gram76_left_eq box27658_0_gram76_right_eq box27658_0_gram77_checked box27658_0_gram98_checked

def box27658_0_gram0 : Tree 12 := .split 2 0xb1849563 0 7 (108883598559678) box27658_0_gram1 box27658_0_gram76
private theorem box27658_0_gram0_checked : box27658_0_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_start = true :=
  Tree.checkToFrom_split_eq box27658_0_gram0_run box27658_0_gram0_left_eq box27658_0_gram0_right_eq box27658_0_gram1_checked box27658_0_gram76_checked

def box27658_0 : CoherenceTree 12 := .box box27658_0_gram0

theorem box27658_0_checked : box27658_0.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27658_0_gram0)
    box27658_0_start_eq box27658_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
