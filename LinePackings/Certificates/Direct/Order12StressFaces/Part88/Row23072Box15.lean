module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.box23072_15_gram192

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_15_gram25 : Tree 12 := .split 2 0xb210b051 0 5 (177467398948010) box23072_15_gram26 box23072_15_gram31
private theorem box23072_15_gram25_checked : box23072_15_gram25.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram25_run box23072_15_gram25_left_eq box23072_15_gram25_right_eq box23072_15_gram26_checked box23072_15_gram31_checked

def box23072_15_gram40 : Tree 12 := .split 6 0x61b56052651061b561b0b051 0 5 (177467398948010) box23072_15_gram41 box23072_15_gram46
private theorem box23072_15_gram40_checked : box23072_15_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram40_run box23072_15_gram40_left_eq box23072_15_gram40_right_eq box23072_15_gram41_checked box23072_15_gram46_checked

def box23072_15_gram24 : Tree 12 := .split 1 0x8051 1 11 (93977199178329) box23072_15_gram25 box23072_15_gram40
private theorem box23072_15_gram24_checked : box23072_15_gram24.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram24_run box23072_15_gram24_left_eq box23072_15_gram24_right_eq box23072_15_gram25_checked box23072_15_gram40_checked

def box23072_15_gram84 : Tree 12 := .split 10 0x60526510605261b061b565b2b251b05180512150 1 11 (104660670382450) box23072_15_gram85 box23072_15_gram100
private theorem box23072_15_gram84_checked : box23072_15_gram84.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram84_run box23072_15_gram84_left_eq box23072_15_gram84_right_eq box23072_15_gram85_checked box23072_15_gram100_checked

def box23072_15_gram121 : Tree 12 := .split 8 0xb490b960b46061b565b254b1b251b051 0 5 (204326947865867) box23072_15_gram122 box23072_15_gram129
private theorem box23072_15_gram121_checked : box23072_15_gram121.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram111_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram121_run box23072_15_gram121_left_eq box23072_15_gram121_right_eq box23072_15_gram122_checked box23072_15_gram129_checked

def box23072_15_gram111 : Tree 12 := .split 6 0x802182532153321021505310 1 11 (104660670382450) box23072_15_gram112 box23072_15_gram121
private theorem box23072_15_gram111_checked : box23072_15_gram111.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram111_run box23072_15_gram111_left_eq box23072_15_gram111_right_eq box23072_15_gram112_checked box23072_15_gram121_checked

def box23072_15_gram83 : Tree 12 := .split 0 0x0 0 5 (198955038082296) box23072_15_gram84 box23072_15_gram111
private theorem box23072_15_gram83_checked : box23072_15_gram83.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram83_run box23072_15_gram83_left_eq box23072_15_gram83_right_eq box23072_15_gram84_checked box23072_15_gram111_checked

def box23072_15_gram61 : Tree 12 := .split 2 0x73855310 1 11 (93977199178329) box23072_15_gram62 box23072_15_gram83
private theorem box23072_15_gram61_checked : box23072_15_gram61.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram61_run box23072_15_gram61_left_eq box23072_15_gram61_right_eq box23072_15_gram62_checked box23072_15_gram83_checked

def box23072_15_gram23 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box23072_15_gram24 box23072_15_gram61
private theorem box23072_15_gram23_checked : box23072_15_gram23.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram23_run box23072_15_gram23_left_eq box23072_15_gram23_right_eq box23072_15_gram24_checked box23072_15_gram61_checked

def box23072_15_gram3 : Tree 12 := .split 0 0x0 1 11 (72610256770087) box23072_15_gram4 box23072_15_gram23
private theorem box23072_15_gram3_checked : box23072_15_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram3_run box23072_15_gram3_left_eq box23072_15_gram3_right_eq box23072_15_gram4_checked box23072_15_gram23_checked

def box23072_15_gram1 : Tree 12 := .split 7 0x5021213032102153321021303210 0 5 (166723579380867) box23072_15_gram2 box23072_15_gram3
private theorem box23072_15_gram1_checked : box23072_15_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram1_run box23072_15_gram1_left_eq box23072_15_gram1_right_eq box23072_15_gram2_checked box23072_15_gram3_checked

def box23072_15_gram161 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box23072_15_gram162 box23072_15_gram169
private theorem box23072_15_gram161_checked : box23072_15_gram161.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram161_run box23072_15_gram161_left_eq box23072_15_gram161_right_eq box23072_15_gram162_checked box23072_15_gram169_checked

def box23072_15_gram160 : Tree 12 := .split 7 0x8021825321533210738521505310 1 11 (126027612790693) box23072_15_gram161 box23072_15_gram176
private theorem box23072_15_gram160_checked : box23072_15_gram160.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram150_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram160_run box23072_15_gram160_left_eq box23072_15_gram160_right_eq box23072_15_gram161_checked box23072_15_gram176_checked

def box23072_15_gram150 : Tree 12 := .split 3 0x61b061b5b051 0 5 (198955038082296) box23072_15_gram151 box23072_15_gram160
private theorem box23072_15_gram150_checked : box23072_15_gram150.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram150_run box23072_15_gram150_left_eq box23072_15_gram150_right_eq box23072_15_gram151_checked box23072_15_gram160_checked

def box23072_15_gram149 : Tree 12 := .split 0 0x0 1 11 (136711083994814) box23072_15_gram150 box23072_15_gram183
private theorem box23072_15_gram149_checked : box23072_15_gram149.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram139_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram149_run box23072_15_gram149_left_eq box23072_15_gram149_right_eq box23072_15_gram150_checked box23072_15_gram183_checked

def box23072_15_gram139 : Tree 12 := .split 0 0x0 0 5 (188211218515153) box23072_15_gram140 box23072_15_gram149
private theorem box23072_15_gram139_checked : box23072_15_gram139.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram139_run box23072_15_gram139_left_eq box23072_15_gram139_right_eq box23072_15_gram140_checked box23072_15_gram149_checked

def box23072_15_gram138 : Tree 12 := .split 8 0x21533210215321303210215321303210 1 11 (158078026403057) box23072_15_gram139 box23072_15_gram192
private theorem box23072_15_gram138_checked : box23072_15_gram138.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram138_run box23072_15_gram138_left_eq box23072_15_gram138_right_eq box23072_15_gram139_checked box23072_15_gram192_checked

def box23072_15_gram136 : Tree 12 := .split 7 0x5021213032102153321021303210 0 5 (166723579380867) box23072_15_gram137 box23072_15_gram138
private theorem box23072_15_gram136_checked : box23072_15_gram136.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram136_run box23072_15_gram136_left_eq box23072_15_gram136_right_eq box23072_15_gram137_checked box23072_15_gram138_checked

def box23072_15_gram0 : Tree 12 := .split 14 0x80515021a064215364902130321064a942a671852185b275a964a062 1 11 (115344141586572) box23072_15_gram1 box23072_15_gram136
private theorem box23072_15_gram0_checked : box23072_15_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_start = true :=
  Tree.checkToFrom_split_eq box23072_15_gram0_run box23072_15_gram0_left_eq box23072_15_gram0_right_eq box23072_15_gram1_checked box23072_15_gram136_checked

def box23072_15 : CoherenceTree 12 := .box box23072_15_gram0

theorem box23072_15_checked : box23072_15.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23072_15_gram0)
    box23072_15_start_eq box23072_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
