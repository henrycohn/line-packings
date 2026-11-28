module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram189
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.box27658_10_gram190

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_10_gram16 : Tree 12 := .split 2 0xb3844371 0 7 (67538954519942) box27658_10_gram17 box27658_10_gram30
private theorem box27658_10_gram16_checked : box27658_10_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram16_run box27658_10_gram16_left_eq box27658_10_gram16_right_eq box27658_10_gram17_checked box27658_10_gram30_checked

def box27658_10_gram10 : Tree 12 := .split 1 0x8071 1 7 (-130742997529919) box27658_10_gram11 box27658_10_gram16
private theorem box27658_10_gram10_checked : box27658_10_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram10_run box27658_10_gram10_left_eq box27658_10_gram10_right_eq box27658_10_gram11_checked box27658_10_gram16_checked

def box27658_10_gram2 : Tree 12 := .split 0 0x0 0 7 (53161209301378) box27658_10_gram3 box27658_10_gram10
private theorem box27658_10_gram2_checked : box27658_10_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram2_run box27658_10_gram2_left_eq box27658_10_gram2_right_eq box27658_10_gram3_checked box27658_10_gram10_checked

def box27658_10_gram1 : Tree 12 := .split 5 0x3210a175827132717041 0 7 (81916699738507) box27658_10_gram2 box27658_10_gram37
private theorem box27658_10_gram1_checked : box27658_10_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram1_run box27658_10_gram1_left_eq box27658_10_gram1_right_eq box27658_10_gram2_checked box27658_10_gram37_checked

def box27658_10_gram54 : Tree 12 := .split 0 0x0 1 7 (-103645249932293) box27658_10_gram55 box27658_10_gram70
private theorem box27658_10_gram54_checked : box27658_10_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram54_run box27658_10_gram54_left_eq box27658_10_gram54_right_eq box27658_10_gram55_checked box27658_10_gram70_checked

def box27658_10_gram53 : Tree 12 := .split 1 0x8071 0 7 (91244018958479) box27658_10_gram54 box27658_10_gram81
private theorem box27658_10_gram53_checked : box27658_10_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram53_run box27658_10_gram53_left_eq box27658_10_gram53_right_eq box27658_10_gram54_checked box27658_10_gram81_checked

def box27658_10_gram114 : Tree 12 := .split 1 0x8071 1 7 (-81005383912853) box27658_10_gram115 box27658_10_gram134
private theorem box27658_10_gram114_checked : box27658_10_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram104_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram114_run box27658_10_gram114_left_eq box27658_10_gram114_right_eq box27658_10_gram115_checked box27658_10_gram134_checked

def box27658_10_gram104 : Tree 12 := .split 2 0x85415471 0 7 (91244018958479) box27658_10_gram105 box27658_10_gram114
private theorem box27658_10_gram104_checked : box27658_10_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram104_run box27658_10_gram104_left_eq box27658_10_gram104_right_eq box27658_10_gram105_checked box27658_10_gram114_checked

def box27658_10_gram52 : Tree 12 := .split 0 0x0 1 7 (-92325316922573) box27658_10_gram53 box27658_10_gram104
private theorem box27658_10_gram52_checked : box27658_10_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram52_run box27658_10_gram52_left_eq box27658_10_gram52_right_eq box27658_10_gram53_checked box27658_10_gram104_checked

def box27658_10_gram40 : Tree 12 := .split 0 0x0 0 7 (68964585593736) box27658_10_gram41 box27658_10_gram52
private theorem box27658_10_gram40_checked : box27658_10_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram40_run box27658_10_gram40_left_eq box27658_10_gram40_right_eq box27658_10_gram41_checked box27658_10_gram52_checked

def box27658_10_gram39 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27658_10_gram40 box27658_10_gram147
private theorem box27658_10_gram39_checked : box27658_10_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram39_run box27658_10_gram39_left_eq box27658_10_gram39_right_eq box27658_10_gram40_checked box27658_10_gram147_checked

def box27658_10_gram153 : Tree 12 := .split 0 0x0 1 7 (-80876815387953) box27658_10_gram154 box27658_10_gram163
private theorem box27658_10_gram153_checked : box27658_10_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram152_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram153_run box27658_10_gram153_left_eq box27658_10_gram153_right_eq box27658_10_gram154_checked box27658_10_gram163_checked

def box27658_10_gram152 : Tree 12 := .split 2 0x85415471 0 7 (135642812956306) box27658_10_gram153 box27658_10_gram188
private theorem box27658_10_gram152_checked : box27658_10_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram150_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram152_run box27658_10_gram152_left_eq box27658_10_gram152_right_eq box27658_10_gram153_checked box27658_10_gram188_checked

def box27658_10_gram150 : Tree 12 := .split 0 0x0 1 7 (-92068179872774) box27658_10_gram151 box27658_10_gram152
private theorem box27658_10_gram150_checked : box27658_10_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram149_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram150_run box27658_10_gram150_left_eq box27658_10_gram150_right_eq box27658_10_gram151_checked box27658_10_gram152_checked

def box27658_10_gram149 : Tree 12 := .split 1 0x8071 0 7 (157762173589390) box27658_10_gram150 box27658_10_gram189
private theorem box27658_10_gram149_checked : box27658_10_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram149_run box27658_10_gram149_left_eq box27658_10_gram149_right_eq box27658_10_gram150_checked box27658_10_gram189_checked

def box27658_10_gram148 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27658_10_gram149 box27658_10_gram190
private theorem box27658_10_gram148_checked : box27658_10_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram148_run box27658_10_gram148_left_eq box27658_10_gram148_right_eq box27658_10_gram149_checked box27658_10_gram190_checked

def box27658_10_gram38 : Tree 12 := .split 0 0x0 0 7 (113523452323222) box27658_10_gram39 box27658_10_gram148
private theorem box27658_10_gram38_checked : box27658_10_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram38_run box27658_10_gram38_left_eq box27658_10_gram38_right_eq box27658_10_gram39_checked box27658_10_gram148_checked

def box27658_10_gram0 : Tree 12 := .split 3 0xb184a1526152 1 7 (-114965182942013) box27658_10_gram1 box27658_10_gram38
private theorem box27658_10_gram0_checked : box27658_10_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_start = true :=
  Tree.checkToFrom_split_eq box27658_10_gram0_run box27658_10_gram0_left_eq box27658_10_gram0_right_eq box27658_10_gram1_checked box27658_10_gram38_checked

def box27658_10 : CoherenceTree 12 := .box box27658_10_gram0

theorem box27658_10_checked : box27658_10.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27658_10_gram0)
    box27658_10_start_eq box27658_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
