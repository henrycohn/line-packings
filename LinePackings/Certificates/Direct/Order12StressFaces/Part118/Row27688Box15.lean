module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.box27688_15_gram156

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_15_gram20 : Tree 12 := .split 1 0x8271 3 7 (48582726188716) box27688_15_gram21 box27688_15_gram44
private theorem box27688_15_gram20_checked : box27688_15_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram20_run box27688_15_gram20_left_eq box27688_15_gram20_right_eq box27688_15_gram21_checked box27688_15_gram44_checked

def box27688_15_gram66 : Tree 12 := .split 3 0x43a7a471a187 3 7 (39229549071159) box27688_15_gram67 box27688_15_gram74
private theorem box27688_15_gram66_checked : box27688_15_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram66_run box27688_15_gram66_left_eq box27688_15_gram66_right_eq box27688_15_gram67_checked box27688_15_gram74_checked

def box27688_15_gram52 : Tree 12 := .split 1 0xa387 1 7 (-83293727974209) box27688_15_gram53 box27688_15_gram66
private theorem box27688_15_gram52_checked : box27688_15_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram52_run box27688_15_gram52_left_eq box27688_15_gram52_right_eq box27688_15_gram53_checked box27688_15_gram66_checked

def box27688_15_gram81 : Tree 12 := .split 7 0x43a7a471a387a187a08781737031 1 7 (-83293727974209) box27688_15_gram82 box27688_15_gram91
private theorem box27688_15_gram81_checked : box27688_15_gram81.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram81_run box27688_15_gram81_left_eq box27688_15_gram81_right_eq box27688_15_gram82_checked box27688_15_gram91_checked

def box27688_15_gram51 : Tree 12 := .split 0 0x0 3 7 (48582726188716) box27688_15_gram52 box27688_15_gram81
private theorem box27688_15_gram51_checked : box27688_15_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram51_run box27688_15_gram51_left_eq box27688_15_gram51_right_eq box27688_15_gram52_checked box27688_15_gram81_checked

def box27688_15_gram19 : Tree 12 := .split 0 0x0 1 7 (-93977199178330) box27688_15_gram20 box27688_15_gram51
private theorem box27688_15_gram19_checked : box27688_15_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram19_run box27688_15_gram19_left_eq box27688_15_gram19_right_eq box27688_15_gram20_checked box27688_15_gram51_checked

def box27688_15_gram18 : Tree 12 := .split 0 0x0 3 7 (67289080423830) box27688_15_gram19 box27688_15_gram98
private theorem box27688_15_gram18_checked : box27688_15_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram18_run box27688_15_gram18_left_eq box27688_15_gram18_right_eq box27688_15_gram19_checked box27688_15_gram98_checked

def box27688_15_gram110 : Tree 12 := .split 4 0x43a7a471a387a187 1 7 (-61926785565966) box27688_15_gram111 box27688_15_gram124
private theorem box27688_15_gram110_checked : box27688_15_gram110.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram110_run box27688_15_gram110_left_eq box27688_15_gram110_right_eq box27688_15_gram111_checked box27688_15_gram124_checked

def box27688_15_gram109 : Tree 12 := .split 0 0x0 3 7 (48582726188716) box27688_15_gram110 box27688_15_gram129
private theorem box27688_15_gram109_checked : box27688_15_gram109.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram109_run box27688_15_gram109_left_eq box27688_15_gram109_right_eq box27688_15_gram110_checked box27688_15_gram129_checked

def box27688_15_gram108 : Tree 12 := .split 0 0x0 1 7 (-51243314361845) box27688_15_gram109 box27688_15_gram136
private theorem box27688_15_gram108_checked : box27688_15_gram108.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram108_run box27688_15_gram108_left_eq box27688_15_gram108_right_eq box27688_15_gram109_checked box27688_15_gram136_checked

def box27688_15_gram107 : Tree 12 := .split 2 0xa1877541 3 7 (67289080423830) box27688_15_gram108 box27688_15_gram147
private theorem box27688_15_gram107_checked : box27688_15_gram107.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram107_run box27688_15_gram107_left_eq box27688_15_gram107_right_eq box27688_15_gram108_checked box27688_15_gram147_checked

def box27688_15_gram17 : Tree 12 := .split 0 0x0 1 7 (-72610256770087) box27688_15_gram18 box27688_15_gram107
private theorem box27688_15_gram17_checked : box27688_15_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram17_run box27688_15_gram17_left_eq box27688_15_gram17_right_eq box27688_15_gram18_checked box27688_15_gram107_checked

def box27688_15_gram16 : Tree 12 := .split 0 0x0 3 7 (104701788894059) box27688_15_gram17 box27688_15_gram156
private theorem box27688_15_gram16_checked : box27688_15_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram16_run box27688_15_gram16_left_eq box27688_15_gram16_right_eq box27688_15_gram17_checked box27688_15_gram156_checked

def box27688_15_gram0 : Tree 12 := .split 15 0x3210b27676b22130321073a896b7a4b792b7b397b27676b2548143902130 1 7 (-115344141586572) box27688_15_gram1 box27688_15_gram16
private theorem box27688_15_gram0_checked : box27688_15_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_start = true :=
  Tree.checkToFrom_split_eq box27688_15_gram0_run box27688_15_gram0_left_eq box27688_15_gram0_right_eq box27688_15_gram1_checked box27688_15_gram16_checked

def box27688_15 : CoherenceTree 12 := .box box27688_15_gram0

theorem box27688_15_checked : box27688_15.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27688_15_gram0)
    box27688_15_start_eq box27688_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
