module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram172
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.box27658_9_gram174

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_9_gram16 : Tree 12 := .split 4 0xb384a45143505471 0 7 (67008763600708) box27658_9_gram17 box27658_9_gram30
private theorem box27658_9_gram16_checked : box27658_9_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram16_run box27658_9_gram16_left_eq box27658_9_gram16_right_eq box27658_9_gram17_checked box27658_9_gram30_checked

def box27658_9_gram10 : Tree 12 := .split 1 0x5021 1 7 (-131380323393543) box27658_9_gram11 box27658_9_gram16
private theorem box27658_9_gram10_checked : box27658_9_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram10_run box27658_9_gram10_left_eq box27658_9_gram10_right_eq box27658_9_gram11_checked box27658_9_gram16_checked

def box27658_9_gram2 : Tree 12 := .split 0 0x0 0 7 (52444978021110) box27658_9_gram3 box27658_9_gram10
private theorem box27658_9_gram2_checked : box27658_9_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram2_run box27658_9_gram2_left_eq box27658_9_gram2_right_eq box27658_9_gram3_checked box27658_9_gram10_checked

def box27658_9_gram1 : Tree 12 := .split 4 0x3210a17591748271 0 7 (81572549180307) box27658_9_gram2 box27658_9_gram41
private theorem box27658_9_gram1_checked : box27658_9_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram1_run box27658_9_gram1_left_eq box27658_9_gram1_right_eq box27658_9_gram2_checked box27658_9_gram41_checked

def box27658_9_gram58 : Tree 12 := .split 0 0x0 1 7 (-103427988558199) box27658_9_gram59 box27658_9_gram72
private theorem box27658_9_gram58_checked : box27658_9_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram58_run box27658_9_gram58_left_eq box27658_9_gram58_right_eq box27658_9_gram59_checked box27658_9_gram72_checked

def box27658_9_gram57 : Tree 12 := .split 2 0x82718071 0 7 (90892233129131) box27658_9_gram58 box27658_9_gram81
private theorem box27658_9_gram57_checked : box27658_9_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram57_run box27658_9_gram57_left_eq box27658_9_gram57_right_eq box27658_9_gram58_checked box27658_9_gram81_checked

def box27658_9_gram110 : Tree 12 := .split 0 0x0 1 7 (-80539250930689) box27658_9_gram111 box27658_9_gram128
private theorem box27658_9_gram110_checked : box27658_9_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram100_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram110_run box27658_9_gram110_left_eq box27658_9_gram110_right_eq box27658_9_gram111_checked box27658_9_gram128_checked

def box27658_9_gram100 : Tree 12 := .split 3 0x854195745471 0 7 (90892233129131) box27658_9_gram101 box27658_9_gram110
private theorem box27658_9_gram100_checked : box27658_9_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram100_run box27658_9_gram100_left_eq box27658_9_gram100_right_eq box27658_9_gram101_checked box27658_9_gram110_checked

def box27658_9_gram56 : Tree 12 := .split 0 0x0 1 7 (-91983619744444) box27658_9_gram57 box27658_9_gram100
private theorem box27658_9_gram56_checked : box27658_9_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram56_run box27658_9_gram56_left_eq box27658_9_gram56_right_eq box27658_9_gram57_checked box27658_9_gram100_checked

def box27658_9_gram46 : Tree 12 := .split 0 0x0 0 7 (68367291040059) box27658_9_gram47 box27658_9_gram56
private theorem box27658_9_gram46_checked : box27658_9_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram46_run box27658_9_gram46_left_eq box27658_9_gram46_right_eq box27658_9_gram47_checked box27658_9_gram56_checked

def box27658_9_gram45 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27658_9_gram46 box27658_9_gram139
private theorem box27658_9_gram45_checked : box27658_9_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram45_run box27658_9_gram45_left_eq box27658_9_gram45_right_eq box27658_9_gram46_checked box27658_9_gram139_checked

def box27658_9_gram145 : Tree 12 := .split 0 0x0 1 7 (-80539250930689) box27658_9_gram146 box27658_9_gram155
private theorem box27658_9_gram145_checked : box27658_9_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram144_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram145_run box27658_9_gram145_left_eq box27658_9_gram145_right_eq box27658_9_gram146_checked box27658_9_gram155_checked

def box27658_9_gram144 : Tree 12 := .split 2 0x85415471 0 7 (135849427602505) box27658_9_gram145 box27658_9_gram172
private theorem box27658_9_gram144_checked : box27658_9_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram142_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram144_run box27658_9_gram144_left_eq box27658_9_gram144_right_eq box27658_9_gram145_checked box27658_9_gram172_checked

def box27658_9_gram142 : Tree 12 := .split 0 0x0 1 7 (-91983619744444) box27658_9_gram143 box27658_9_gram144
private theorem box27658_9_gram142_checked : box27658_9_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram141_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram142_run box27658_9_gram142_left_eq box27658_9_gram142_right_eq box27658_9_gram143_checked box27658_9_gram144_checked

def box27658_9_gram141 : Tree 12 := .split 1 0x8071 0 7 (158281679986807) box27658_9_gram142 box27658_9_gram173
private theorem box27658_9_gram141_checked : box27658_9_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram140_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram141_run box27658_9_gram141_left_eq box27658_9_gram141_right_eq box27658_9_gram142_checked box27658_9_gram173_checked

def box27658_9_gram140 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27658_9_gram141 box27658_9_gram174
private theorem box27658_9_gram140_checked : box27658_9_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram140_run box27658_9_gram140_left_eq box27658_9_gram140_right_eq box27658_9_gram141_checked box27658_9_gram174_checked

def box27658_9_gram44 : Tree 12 := .split 0 0x0 0 7 (113417175218204) box27658_9_gram45 box27658_9_gram140
private theorem box27658_9_gram44_checked : box27658_9_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram44_run box27658_9_gram44_left_eq box27658_9_gram44_right_eq box27658_9_gram45_checked box27658_9_gram140_checked

def box27658_9_gram0 : Tree 12 := .split 3 0xb184a1526152 1 7 (-114872357371954) box27658_9_gram1 box27658_9_gram44
private theorem box27658_9_gram0_checked : box27658_9_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_start = true :=
  Tree.checkToFrom_split_eq box27658_9_gram0_run box27658_9_gram0_left_eq box27658_9_gram0_right_eq box27658_9_gram1_checked box27658_9_gram44_checked

def box27658_9 : CoherenceTree 12 := .box box27658_9_gram0

theorem box27658_9_checked : box27658_9.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27658_9_gram0)
    box27658_9_start_eq box27658_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
