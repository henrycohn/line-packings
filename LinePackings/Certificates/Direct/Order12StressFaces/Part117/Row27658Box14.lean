module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram189
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.box27658_14_gram230

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_14_gram15 : Tree 12 := .split 9 0x21303210b384435021308073507332707310 1 7 (-121418687706726) box27658_14_gram16 box27658_14_gram25
private theorem box27658_14_gram15_checked : box27658_14_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram15_run box27658_14_gram15_left_eq box27658_14_gram15_right_eq box27658_14_gram16_checked box27658_14_gram25_checked

def box27658_14_gram14 : Tree 12 := .split 1 0x5471 0 7 (67984642802610) box27658_14_gram15 box27658_14_gram32
private theorem box27658_14_gram14_checked : box27658_14_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram14_run box27658_14_gram14_left_eq box27658_14_gram14_right_eq box27658_14_gram15_checked box27658_14_gram32_checked

def box27658_14_gram8 : Tree 12 := .split 1 0x8071 1 7 (-128026980461508) box27658_14_gram9 box27658_14_gram14
private theorem box27658_14_gram8_checked : box27658_14_gram8.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram8_run box27658_14_gram8_left_eq box27658_14_gram8_right_eq box27658_14_gram9_checked box27658_14_gram14_checked

def box27658_14_gram2 : Tree 12 := .split 2 0x95749740 0 7 (54915882621310) box27658_14_gram3 box27658_14_gram8
private theorem box27658_14_gram2_checked : box27658_14_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram2_run box27658_14_gram2_left_eq box27658_14_gram2_right_eq box27658_14_gram3_checked box27658_14_gram8_checked

def box27658_14_gram1 : Tree 12 := .split 11 0x50213210974121303210917371308271327173517041 0 7 (81053402983910) box27658_14_gram2 box27658_14_gram39
private theorem box27658_14_gram1_checked : box27658_14_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram1_run box27658_14_gram1_left_eq box27658_14_gram1_right_eq box27658_14_gram2_checked box27658_14_gram39_checked

def box27658_14_gram46 : Tree 12 := .split 5 0x73203210213086533270 1 7 (-104056390865289) box27658_14_gram47 box27658_14_gram54
private theorem box27658_14_gram46_checked : box27658_14_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram46_run box27658_14_gram46_left_eq box27658_14_gram46_right_eq box27658_14_gram47_checked box27658_14_gram54_checked

def box27658_14_gram44 : Tree 12 := .split 0 0x0 0 7 (50056480677171) box27658_14_gram45 box27658_14_gram46
private theorem box27658_14_gram44_checked : box27658_14_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram44_run box27658_14_gram44_left_eq box27658_14_gram44_right_eq box27658_14_gram45_checked box27658_14_gram46_checked

def box27658_14_gram43 : Tree 12 := .split 7 0x3210213032102130321021303270 1 7 (-93302386778635) box27658_14_gram44 box27658_14_gram57
private theorem box27658_14_gram43_checked : box27658_14_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram43_run box27658_14_gram43_left_eq box27658_14_gram43_right_eq box27658_14_gram44_checked box27658_14_gram57_checked

def box27658_14_gram61 : Tree 12 := .split 3 0x865354718071 0 7 (81973658304862) box27658_14_gram62 box27658_14_gram75
private theorem box27658_14_gram61_checked : box27658_14_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram61_run box27658_14_gram61_left_eq box27658_14_gram61_right_eq box27658_14_gram62_checked box27658_14_gram75_checked

def box27658_14_gram84 : Tree 12 := .split 4 0xb3848653a4515471 0 7 (81973658304862) box27658_14_gram85 box27658_14_gram92
private theorem box27658_14_gram84_checked : box27658_14_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram84_run box27658_14_gram84_left_eq box27658_14_gram84_right_eq box27658_14_gram85_checked box27658_14_gram92_checked

def box27658_14_gram60 : Tree 12 := .split 0 0x0 1 7 (-104056390865289) box27658_14_gram61 box27658_14_gram84
private theorem box27658_14_gram60_checked : box27658_14_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram60_run box27658_14_gram60_left_eq box27658_14_gram60_right_eq box27658_14_gram61_checked box27658_14_gram84_checked

def box27658_14_gram59 : Tree 12 := .split 1 0x8071 0 7 (92612717514093) box27658_14_gram60 box27658_14_gram101
private theorem box27658_14_gram59_checked : box27658_14_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram59_run box27658_14_gram59_left_eq box27658_14_gram59_right_eq box27658_14_gram60_checked box27658_14_gram101_checked

def box27658_14_gram121 : Tree 12 := .split 8 0xb3844350502121303210213032707310 1 7 (-82548382691981) box27658_14_gram122 box27658_14_gram135
private theorem box27658_14_gram121_checked : box27658_14_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram120_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram121_run box27658_14_gram121_left_eq box27658_14_gram121_right_eq box27658_14_gram122_checked box27658_14_gram135_checked

def box27658_14_gram143 : Tree 12 := .split 3 0x435080715071 0 7 (103251776723324) box27658_14_gram144 box27658_14_gram155
private theorem box27658_14_gram143_checked : box27658_14_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram142_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram143_run box27658_14_gram143_left_eq box27658_14_gram143_right_eq box27658_14_gram144_checked box27658_14_gram155_checked

def box27658_14_gram142 : Tree 12 := .split 1 0x8071 1 7 (-82548382691981) box27658_14_gram143 box27658_14_gram170
private theorem box27658_14_gram142_checked : box27658_14_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram120_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram142_run box27658_14_gram142_left_eq box27658_14_gram142_right_eq box27658_14_gram143_checked box27658_14_gram170_checked

def box27658_14_gram120 : Tree 12 := .split 1 0x5471 0 7 (92612717514093) box27658_14_gram121 box27658_14_gram142
private theorem box27658_14_gram120_checked : box27658_14_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram120_run box27658_14_gram120_left_eq box27658_14_gram120_right_eq box27658_14_gram121_checked box27658_14_gram142_checked

def box27658_14_gram58 : Tree 12 := .split 0 0x0 1 7 (-93302386778635) box27658_14_gram59 box27658_14_gram120
private theorem box27658_14_gram58_checked : box27658_14_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram58_run box27658_14_gram58_left_eq box27658_14_gram58_right_eq box27658_14_gram59_checked box27658_14_gram120_checked

def box27658_14_gram42 : Tree 12 := .split 0 0x0 0 7 (71334599095632) box27658_14_gram43 box27658_14_gram58
private theorem box27658_14_gram42_checked : box27658_14_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram42_run box27658_14_gram42_left_eq box27658_14_gram42_right_eq box27658_14_gram43_checked box27658_14_gram58_checked

def box27658_14_gram41 : Tree 12 := .split 0 0x0 1 7 (-71794378605327) box27658_14_gram42 box27658_14_gram189
private theorem box27658_14_gram41_checked : box27658_14_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram41_run box27658_14_gram41_left_eq box27658_14_gram41_right_eq box27658_14_gram42_checked box27658_14_gram189_checked

def box27658_14_gram196 : Tree 12 := .split 0 0x0 1 7 (-79598650570950) box27658_14_gram197 box27658_14_gram206
private theorem box27658_14_gram196_checked : box27658_14_gram196.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram195_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram196_run box27658_14_gram196_left_eq box27658_14_gram196_right_eq box27658_14_gram197_checked box27658_14_gram206_checked

def box27658_14_gram195 : Tree 12 := .split 5 0x97534350954054715071 0 7 (123898471293618) box27658_14_gram196 box27658_14_gram221
private theorem box27658_14_gram195_checked : box27658_14_gram195.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram193_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram195_run box27658_14_gram195_left_eq box27658_14_gram195_right_eq box27658_14_gram196_checked box27658_14_gram221_checked

def box27658_14_gram193 : Tree 12 := .split 0 0x0 1 7 (-87402922536573) box27658_14_gram194 box27658_14_gram195
private theorem box27658_14_gram193_checked : box27658_14_gram193.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram192_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram193_run box27658_14_gram193_left_eq box27658_14_gram193_right_eq box27658_14_gram194_checked box27658_14_gram195_checked

def box27658_14_gram192 : Tree 12 := .split 0 0x0 0 7 (133906106654682) box27658_14_gram193 box27658_14_gram228
private theorem box27658_14_gram192_checked : box27658_14_gram192.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram191_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram192_run box27658_14_gram192_left_eq box27658_14_gram192_right_eq box27658_14_gram193_checked box27658_14_gram228_checked

def box27658_14_gram191 : Tree 12 := .split 1 0x8071 0 7 (153921377376810) box27658_14_gram192 box27658_14_gram229
private theorem box27658_14_gram191_checked : box27658_14_gram191.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram190_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram191_run box27658_14_gram191_left_eq box27658_14_gram191_right_eq box27658_14_gram192_checked box27658_14_gram229_checked

def box27658_14_gram190 : Tree 12 := .split 0 0x0 1 7 (-71794378605327) box27658_14_gram191 box27658_14_gram230
private theorem box27658_14_gram190_checked : box27658_14_gram190.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram190_run box27658_14_gram190_left_eq box27658_14_gram190_right_eq box27658_14_gram191_checked box27658_14_gram230_checked

def box27658_14_gram40 : Tree 12 := .split 0 0x0 0 7 (113890835932555) box27658_14_gram41 box27658_14_gram190
private theorem box27658_14_gram40_checked : box27658_14_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram40_run box27658_14_gram40_left_eq box27658_14_gram40_right_eq box27658_14_gram41_checked box27658_14_gram190_checked

def box27658_14_gram0 : Tree 12 := .split 4 0xb1847653a1526152 1 7 (-114810394951943) box27658_14_gram1 box27658_14_gram40
private theorem box27658_14_gram0_checked : box27658_14_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_start = true :=
  Tree.checkToFrom_split_eq box27658_14_gram0_run box27658_14_gram0_left_eq box27658_14_gram0_right_eq box27658_14_gram1_checked box27658_14_gram40_checked

def box27658_14 : CoherenceTree 12 := .box box27658_14_gram0

theorem box27658_14_checked : box27658_14.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27658_14_gram0)
    box27658_14_start_eq box27658_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
