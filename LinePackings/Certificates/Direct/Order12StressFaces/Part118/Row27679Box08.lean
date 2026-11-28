module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.box27679_8_gram184

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_8_gram15 : Tree 12 := .split 0 0x0 1 7 (-60887503889422) box27679_8_gram16 box27679_8_gram33
private theorem box27679_8_gram15_checked : box27679_8_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram15_run box27679_8_gram15_left_eq box27679_8_gram15_right_eq box27679_8_gram16_checked box27679_8_gram33_checked

def box27679_8_gram1 : Tree 12 := .split 3 0x549364315431 1 7 (-99543973380752) box27679_8_gram2 box27679_8_gram15
private theorem box27679_8_gram1_checked : box27679_8_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram1_run box27679_8_gram1_left_eq box27679_8_gram1_right_eq box27679_8_gram2_checked box27679_8_gram15_checked

def box27679_8_gram72 : Tree 12 := .split 0 0x0 3 4 (157007243995578) box27679_8_gram73 box27679_8_gram80
private theorem box27679_8_gram72_checked : box27679_8_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram72_run box27679_8_gram72_left_eq box27679_8_gram72_right_eq box27679_8_gram73_checked box27679_8_gram80_checked

def box27679_8_gram66 : Tree 12 := .split 1 0xb384 1 7 (-118872208126417) box27679_8_gram67 box27679_8_gram72
private theorem box27679_8_gram66_checked : box27679_8_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram66_run box27679_8_gram66_left_eq box27679_8_gram66_right_eq box27679_8_gram67_checked box27679_8_gram72_checked

def box27679_8_gram52 : Tree 12 := .split 0 0x0 3 4 (146986131534512) box27679_8_gram53 box27679_8_gram66
private theorem box27679_8_gram52_checked : box27679_8_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram52_run box27679_8_gram52_left_eq box27679_8_gram52_right_eq box27679_8_gram53_checked box27679_8_gram66_checked

def box27679_8_gram50 : Tree 12 := .split 3 0xb18491434031 1 7 (-138200442872082) box27679_8_gram51 box27679_8_gram52
private theorem box27679_8_gram50_checked : box27679_8_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram50_run box27679_8_gram50_left_eq box27679_8_gram50_right_eq box27679_8_gram51_checked box27679_8_gram52_checked

def box27679_8_gram49 : Tree 12 := .split 1 0x8271 3 4 (167028356456644) box27679_8_gram50 box27679_8_gram87
private theorem box27679_8_gram49_checked : box27679_8_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram49_run box27679_8_gram49_left_eq box27679_8_gram49_right_eq box27679_8_gram50_checked box27679_8_gram87_checked

def box27679_8_gram102 : Tree 12 := .split 1 0x8271 3 4 (136965019073446) box27679_8_gram103 box27679_8_gram108
private theorem box27679_8_gram102_checked : box27679_8_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram101_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram102_run box27679_8_gram102_left_eq box27679_8_gram102_right_eq box27679_8_gram103_checked box27679_8_gram108_checked

def box27679_8_gram115 : Tree 12 := .split 0 0x0 3 4 (136965019073446) box27679_8_gram116 box27679_8_gram123
private theorem box27679_8_gram115_checked : box27679_8_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram101_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram115_run box27679_8_gram115_left_eq box27679_8_gram115_right_eq box27679_8_gram116_checked box27679_8_gram123_checked

def box27679_8_gram101 : Tree 12 := .split 2 0x64315431 1 7 (-80215738635087) box27679_8_gram102 box27679_8_gram115
private theorem box27679_8_gram101_checked : box27679_8_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram100_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram101_run box27679_8_gram101_left_eq box27679_8_gram101_right_eq box27679_8_gram102_checked box27679_8_gram115_checked

def box27679_8_gram130 : Tree 12 := .split 0 0x0 1 7 (-80215738635087) box27679_8_gram131 box27679_8_gram148
private theorem box27679_8_gram130_checked : box27679_8_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram100_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram130_run box27679_8_gram130_left_eq box27679_8_gram130_right_eq box27679_8_gram131_checked box27679_8_gram148_checked

def box27679_8_gram100 : Tree 12 := .split 0 0x0 3 4 (146986131534512) box27679_8_gram101 box27679_8_gram130
private theorem box27679_8_gram100_checked : box27679_8_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram99_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram100_run box27679_8_gram100_left_eq box27679_8_gram100_right_eq box27679_8_gram101_checked box27679_8_gram130_checked

def box27679_8_gram161 : Tree 12 := .split 0 0x0 3 4 (146986131534512) box27679_8_gram162 box27679_8_gram175
private theorem box27679_8_gram161_checked : box27679_8_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram161_run box27679_8_gram161_left_eq box27679_8_gram161_right_eq box27679_8_gram162_checked box27679_8_gram175_checked

def box27679_8_gram99 : Tree 12 := .split 2 0xb184b083 1 7 (-60887503889422) box27679_8_gram100 box27679_8_gram161
private theorem box27679_8_gram99_checked : box27679_8_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram98_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram99_run box27679_8_gram99_left_eq box27679_8_gram99_right_eq box27679_8_gram100_checked box27679_8_gram161_checked

def box27679_8_gram98 : Tree 12 := .split 0 0x0 3 4 (167028356456644) box27679_8_gram99 box27679_8_gram184
private theorem box27679_8_gram98_checked : box27679_8_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram98_run box27679_8_gram98_left_eq box27679_8_gram98_right_eq box27679_8_gram99_checked box27679_8_gram184_checked

def box27679_8_gram48 : Tree 12 := .split 1 0xb384 1 7 (-99543973380752) box27679_8_gram49 box27679_8_gram98
private theorem box27679_8_gram48_checked : box27679_8_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram48_run box27679_8_gram48_left_eq box27679_8_gram48_right_eq box27679_8_gram49_checked box27679_8_gram98_checked

def box27679_8_gram0 : Tree 12 := .split 8 0x32102130321021307563716397538531 3 4 (126943906612381) box27679_8_gram1 box27679_8_gram48
private theorem box27679_8_gram0_checked : box27679_8_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_start = true :=
  Tree.checkToFrom_split_eq box27679_8_gram0_run box27679_8_gram0_left_eq box27679_8_gram0_right_eq box27679_8_gram1_checked box27679_8_gram48_checked

def box27679_8 : CoherenceTree 12 := .box box27679_8_gram0

theorem box27679_8_checked : box27679_8.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27679_8_gram0)
    box27679_8_start_eq box27679_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
