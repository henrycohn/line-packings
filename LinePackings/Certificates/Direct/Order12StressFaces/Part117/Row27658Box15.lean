module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram260
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram261
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.box27658_15_gram262

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_15_gram13 : Tree 12 := .split 23 0xb0839053534143509540b38490535341403150214350954021303210403150214350213095738073507332707310 1 7 (-120801123117353) box27658_15_gram14 box27658_15_gram25
private theorem box27658_15_gram13_checked : box27658_15_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram13_run box27658_15_gram13_left_eq box27658_15_gram13_right_eq box27658_15_gram14_checked box27658_15_gram25_checked

def box27658_15_gram12 : Tree 12 := .split 2 0x54714371 0 7 (67281625929527) box27658_15_gram13 box27658_15_gram32
private theorem box27658_15_gram12_checked : box27658_15_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram12_run box27658_15_gram12_left_eq box27658_15_gram12_right_eq box27658_15_gram13_checked box27658_15_gram32_checked

def box27658_15_gram6 : Tree 12 := .split 3 0xb38443507130 1 7 (-127211201799548) box27658_15_gram7 box27658_15_gram12
private theorem box27658_15_gram6_checked : box27658_15_gram6.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram6_run box27658_15_gram6_left_eq box27658_15_gram6_right_eq box27658_15_gram7_checked box27658_15_gram12_checked

def box27658_15_gram2 : Tree 12 := .split 0 0x0 0 7 (54813207937552) box27658_15_gram3 box27658_15_gram6
private theorem box27658_15_gram2_checked : box27658_15_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram2_run box27658_15_gram2_left_eq box27658_15_gram2_right_eq box27658_15_gram3_checked box27658_15_gram6_checked

def box27658_15_gram1 : Tree 12 := .split 20 0x95417031732150212130321054739173713221303210732121303210213032102173827132717351 0 7 (79750043921503) box27658_15_gram2 box27658_15_gram41
private theorem box27658_15_gram1_checked : box27658_15_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram1_run box27658_15_gram1_left_eq box27658_15_gram1_right_eq box27658_15_gram2_checked box27658_15_gram41_checked

def box27658_15_gram48 : Tree 12 := .split 1 0x8653 1 7 (-103826710374963) box27658_15_gram49 box27658_15_gram60
private theorem box27658_15_gram48_checked : box27658_15_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram48_run box27658_15_gram48_left_eq box27658_15_gram48_right_eq box27658_15_gram49_checked box27658_15_gram60_checked

def box27658_15_gram46 : Tree 12 := .split 0 0x0 0 7 (50899150641365) box27658_15_gram47 box27658_15_gram48
private theorem box27658_15_gram46_checked : box27658_15_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram46_run box27658_15_gram46_left_eq box27658_15_gram46_right_eq box27658_15_gram47_checked box27658_15_gram48_checked

def box27658_15_gram45 : Tree 12 := .split 7 0x3210213032102130321021303270 1 7 (-93262376314769) box27658_15_gram46 box27658_15_gram63
private theorem box27658_15_gram45_checked : box27658_15_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram45_run box27658_15_gram45_left_eq box27658_15_gram45_right_eq box27658_15_gram46_checked box27658_15_gram63_checked

def box27658_15_gram67 : Tree 12 := .split 3 0x547182718071 0 7 (82433318673010) box27658_15_gram68 box27658_15_gram83
private theorem box27658_15_gram67_checked : box27658_15_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram67_run box27658_15_gram67_left_eq box27658_15_gram67_right_eq box27658_15_gram68_checked box27658_15_gram83_checked

def box27658_15_gram92 : Tree 12 := .split 1 0x5471 0 7 (82433318673010) box27658_15_gram93 box27658_15_gram104
private theorem box27658_15_gram92_checked : box27658_15_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram92_run box27658_15_gram92_left_eq box27658_15_gram92_right_eq box27658_15_gram93_checked box27658_15_gram104_checked

def box27658_15_gram66 : Tree 12 := .split 0 0x0 1 7 (-103826710374963) box27658_15_gram67 box27658_15_gram92
private theorem box27658_15_gram66_checked : box27658_15_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram66_run box27658_15_gram66_left_eq box27658_15_gram66_right_eq box27658_15_gram67_checked box27658_15_gram92_checked

def box27658_15_gram65 : Tree 12 := .split 1 0x8071 0 7 (92944708016892) box27658_15_gram66 box27658_15_gram117
private theorem box27658_15_gram65_checked : box27658_15_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram65_run box27658_15_gram65_left_eq box27658_15_gram65_right_eq box27658_15_gram66_checked box27658_15_gram117_checked

def box27658_15_gram138 : Tree 12 := .split 3 0x507440714251 0 7 (82433318673010) box27658_15_gram139 box27658_15_gram144
private theorem box27658_15_gram138_checked : box27658_15_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram138_run box27658_15_gram138_left_eq box27658_15_gram138_right_eq box27658_15_gram139_checked box27658_15_gram144_checked

def box27658_15_gram137 : Tree 12 := .split 5 0x21303210213032707310 1 7 (-82698042254575) box27658_15_gram138 box27658_15_gram157
private theorem box27658_15_gram137_checked : box27658_15_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram137_run box27658_15_gram137_left_eq box27658_15_gram137_right_eq box27658_15_gram138_checked box27658_15_gram157_checked

def box27658_15_gram167 : Tree 12 := .split 3 0xb38443505071 0 7 (103456097360774) box27658_15_gram168 box27658_15_gram183
private theorem box27658_15_gram167_checked : box27658_15_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram166_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram167_run box27658_15_gram167_left_eq box27658_15_gram167_right_eq box27658_15_gram168_checked box27658_15_gram183_checked

def box27658_15_gram200 : Tree 12 := .split 1 0x5471 0 7 (103456097360774) box27658_15_gram201 box27658_15_gram210
private theorem box27658_15_gram200_checked : box27658_15_gram200.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram166_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram200_run box27658_15_gram200_left_eq box27658_15_gram200_right_eq box27658_15_gram201_checked box27658_15_gram210_checked

def box27658_15_gram166 : Tree 12 := .split 1 0x8071 1 7 (-82698042254575) box27658_15_gram167 box27658_15_gram200
private theorem box27658_15_gram166_checked : box27658_15_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram166_run box27658_15_gram166_left_eq box27658_15_gram166_right_eq box27658_15_gram167_checked box27658_15_gram200_checked

def box27658_15_gram136 : Tree 12 := .split 1 0x5471 0 7 (92944708016892) box27658_15_gram137 box27658_15_gram166
private theorem box27658_15_gram136_checked : box27658_15_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram136_run box27658_15_gram136_left_eq box27658_15_gram136_right_eq box27658_15_gram137_checked box27658_15_gram166_checked

def box27658_15_gram64 : Tree 12 := .split 0 0x0 1 7 (-93262376314769) box27658_15_gram65 box27658_15_gram136
private theorem box27658_15_gram64_checked : box27658_15_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram64_run box27658_15_gram64_left_eq box27658_15_gram64_right_eq box27658_15_gram65_checked box27658_15_gram136_checked

def box27658_15_gram44 : Tree 12 := .split 0 0x0 0 7 (71921929329129) box27658_15_gram45 box27658_15_gram64
private theorem box27658_15_gram44_checked : box27658_15_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram44_run box27658_15_gram44_left_eq box27658_15_gram44_right_eq box27658_15_gram45_checked box27658_15_gram64_checked

def box27658_15_gram43 : Tree 12 := .split 0 0x0 1 7 (-72133708194380) box27658_15_gram44 box27658_15_gram221
private theorem box27658_15_gram43_checked : box27658_15_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram43_run box27658_15_gram43_left_eq box27658_15_gram43_right_eq box27658_15_gram44_checked box27658_15_gram221_checked

def box27658_15_gram228 : Tree 12 := .split 0 0x0 1 7 (-79547936508862) box27658_15_gram229 box27658_15_gram238
private theorem box27658_15_gram228_checked : box27658_15_gram228.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram227_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram228_run box27658_15_gram228_left_eq box27658_15_gram228_right_eq box27658_15_gram229_checked box27658_15_gram238_checked

def box27658_15_gram227 : Tree 12 := .split 5 0x97534350954054715071 0 7 (123534768449697) box27658_15_gram228 box27658_15_gram253
private theorem box27658_15_gram227_checked : box27658_15_gram227.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram225_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram227_run box27658_15_gram227_left_eq box27658_15_gram227_right_eq box27658_15_gram228_checked box27658_15_gram253_checked

def box27658_15_gram225 : Tree 12 := .split 0 0x0 1 7 (-86962164823344) box27658_15_gram226 box27658_15_gram227
private theorem box27658_15_gram225_checked : box27658_15_gram225.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram224_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram225_run box27658_15_gram225_left_eq box27658_15_gram225_right_eq box27658_15_gram226_checked box27658_15_gram227_checked

def box27658_15_gram224 : Tree 12 := .split 0 0x0 0 7 (133102050194738) box27658_15_gram225 box27658_15_gram260
private theorem box27658_15_gram224_checked : box27658_15_gram224.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram223_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram224_run box27658_15_gram224_left_eq box27658_15_gram224_right_eq box27658_15_gram225_checked box27658_15_gram260_checked

def box27658_15_gram223 : Tree 12 := .split 1 0x8071 0 7 (152236613684821) box27658_15_gram224 box27658_15_gram261
private theorem box27658_15_gram223_checked : box27658_15_gram223.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram222_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram223_run box27658_15_gram223_left_eq box27658_15_gram223_right_eq box27658_15_gram224_checked box27658_15_gram261_checked

def box27658_15_gram222 : Tree 12 := .split 0 0x0 1 7 (-72133708194380) box27658_15_gram223 box27658_15_gram262
private theorem box27658_15_gram222_checked : box27658_15_gram222.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram222_run box27658_15_gram222_left_eq box27658_15_gram222_right_eq box27658_15_gram223_checked box27658_15_gram262_checked

def box27658_15_gram42 : Tree 12 := .split 0 0x0 0 7 (113967486704656) box27658_15_gram43 box27658_15_gram222
private theorem box27658_15_gram42_checked : box27658_15_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram42_run box27658_15_gram42_left_eq box27658_15_gram42_right_eq box27658_15_gram43_checked box27658_15_gram222_checked

def box27658_15_gram0 : Tree 12 := .split 4 0xb1847653a1526152 1 7 (-114391044435157) box27658_15_gram1 box27658_15_gram42
private theorem box27658_15_gram0_checked : box27658_15_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_start = true :=
  Tree.checkToFrom_split_eq box27658_15_gram0_run box27658_15_gram0_left_eq box27658_15_gram0_right_eq box27658_15_gram1_checked box27658_15_gram42_checked

def box27658_15 : CoherenceTree 12 := .box box27658_15_gram0

theorem box27658_15_checked : box27658_15.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27658_15_gram0)
    box27658_15_start_eq box27658_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
