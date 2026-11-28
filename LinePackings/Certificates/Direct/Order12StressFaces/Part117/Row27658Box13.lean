module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.box27658_13_gram214

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_13_gram11 : Tree 12 := .split 10 0x50212130b3845073865343713270974071307310 1 7 (-126658327329366) box27658_13_gram12 box27658_13_gram17
private theorem box27658_13_gram11_checked : box27658_13_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram11_run box27658_13_gram11_left_eq box27658_13_gram11_right_eq box27658_13_gram12_checked box27658_13_gram17_checked

def box27658_13_gram10 : Tree 12 := .split 0 0x0 0 7 (68593712769751) box27658_13_gram11 box27658_13_gram30
private theorem box27658_13_gram10_checked : box27658_13_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram10_run box27658_13_gram10_left_eq box27658_13_gram10_right_eq box27658_13_gram11_checked box27658_13_gram30_checked

def box27658_13_gram2 : Tree 12 := .split 2 0x95749740 0 7 (54956572547277) box27658_13_gram3 box27658_13_gram10
private theorem box27658_13_gram2_checked : box27658_13_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram2_run box27658_13_gram2_left_eq box27658_13_gram2_right_eq box27658_13_gram3_checked box27658_13_gram10_checked

def box27658_13_gram1 : Tree 12 := .split 11 0x97413210917373212130321071302130827132717041 0 7 (82230852992226) box27658_13_gram2 box27658_13_gram37
private theorem box27658_13_gram1_checked : box27658_13_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram1_run box27658_13_gram1_left_eq box27658_13_gram1_right_eq box27658_13_gram2_checked box27658_13_gram37_checked

def box27658_13_gram57 : Tree 12 := .split 3 0x547182718071 0 7 (81510826731528) box27658_13_gram58 box27658_13_gram69
private theorem box27658_13_gram57_checked : box27658_13_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram57_run box27658_13_gram57_left_eq box27658_13_gram57_right_eq box27658_13_gram58_checked box27658_13_gram69_checked

def box27658_13_gram78 : Tree 12 := .split 2 0xa4515471 0 7 (81510826731528) box27658_13_gram79 box27658_13_gram86
private theorem box27658_13_gram78_checked : box27658_13_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram78_run box27658_13_gram78_left_eq box27658_13_gram78_right_eq box27658_13_gram79_checked box27658_13_gram86_checked

def box27658_13_gram56 : Tree 12 := .split 0 0x0 1 7 (-104269197212973) box27658_13_gram57 box27658_13_gram78
private theorem box27658_13_gram56_checked : box27658_13_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram56_run box27658_13_gram56_left_eq box27658_13_gram56_right_eq box27658_13_gram57_checked box27658_13_gram78_checked

def box27658_13_gram55 : Tree 12 := .split 1 0x8071 0 7 (92276533657368) box27658_13_gram56 box27658_13_gram95
private theorem box27658_13_gram55_checked : box27658_13_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram55_run box27658_13_gram55_left_eq box27658_13_gram55_right_eq box27658_13_gram56_checked box27658_13_gram95_checked

def box27658_13_gram137 : Tree 12 := .split 3 0x435054715071 0 7 (103042240583208) box27658_13_gram138 box27658_13_gram145
private theorem box27658_13_gram137_checked : box27658_13_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram136_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram137_run box27658_13_gram137_left_eq box27658_13_gram137_right_eq box27658_13_gram138_checked box27658_13_gram145_checked

def box27658_13_gram136 : Tree 12 := .split 1 0x8071 1 7 (-82387224324217) box27658_13_gram137 box27658_13_gram158
private theorem box27658_13_gram136_checked : box27658_13_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram116_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram136_run box27658_13_gram136_left_eq box27658_13_gram136_right_eq box27658_13_gram137_checked box27658_13_gram158_checked

def box27658_13_gram116 : Tree 12 := .split 1 0x5471 0 7 (92276533657368) box27658_13_gram117 box27658_13_gram136
private theorem box27658_13_gram116_checked : box27658_13_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram116_run box27658_13_gram116_left_eq box27658_13_gram116_right_eq box27658_13_gram117_checked box27658_13_gram136_checked

def box27658_13_gram54 : Tree 12 := .split 0 0x0 1 7 (-93328210768595) box27658_13_gram55 box27658_13_gram116
private theorem box27658_13_gram54_checked : box27658_13_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram54_run box27658_13_gram54_left_eq box27658_13_gram54_right_eq box27658_13_gram55_checked box27658_13_gram116_checked

def box27658_13_gram40 : Tree 12 := .split 0 0x0 0 7 (70745119805688) box27658_13_gram41 box27658_13_gram54
private theorem box27658_13_gram40_checked : box27658_13_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram40_run box27658_13_gram40_left_eq box27658_13_gram40_right_eq box27658_13_gram41_checked box27658_13_gram54_checked

def box27658_13_gram39 : Tree 12 := .split 0 0x0 1 7 (-71446237879839) box27658_13_gram40 box27658_13_gram175
private theorem box27658_13_gram39_checked : box27658_13_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram39_run box27658_13_gram39_left_eq box27658_13_gram39_right_eq box27658_13_gram40_checked box27658_13_gram175_checked

def box27658_13_gram182 : Tree 12 := .split 0 0x0 1 7 (-79641873762880) box27658_13_gram183 box27658_13_gram190
private theorem box27658_13_gram182_checked : box27658_13_gram182.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram181_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram182_run box27658_13_gram182_left_eq box27658_13_gram182_right_eq box27658_13_gram183_checked box27658_13_gram190_checked

def box27658_13_gram181 : Tree 12 := .split 2 0x43505071 0 7 (124250589734703) box27658_13_gram182 box27658_13_gram205
private theorem box27658_13_gram181_checked : box27658_13_gram181.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram179_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram181_run box27658_13_gram181_left_eq box27658_13_gram181_right_eq box27658_13_gram182_checked box27658_13_gram205_checked

def box27658_13_gram179 : Tree 12 := .split 0 0x0 1 7 (-87837509645920) box27658_13_gram180 box27658_13_gram181
private theorem box27658_13_gram179_checked : box27658_13_gram179.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram178_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram179_run box27658_13_gram179_left_eq box27658_13_gram179_right_eq box27658_13_gram180_checked box27658_13_gram181_checked

def box27658_13_gram178 : Tree 12 := .split 0 0x0 0 7 (134693231960359) box27658_13_gram179 box27658_13_gram212
private theorem box27658_13_gram178_checked : box27658_13_gram178.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram177_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram178_run box27658_13_gram178_left_eq box27658_13_gram178_right_eq box27658_13_gram179_checked box27658_13_gram212_checked

def box27658_13_gram177 : Tree 12 := .split 1 0x8071 0 7 (155578516411671) box27658_13_gram178 box27658_13_gram213
private theorem box27658_13_gram177_checked : box27658_13_gram177.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram176_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram177_run box27658_13_gram177_left_eq box27658_13_gram177_right_eq box27658_13_gram178_checked box27658_13_gram213_checked

def box27658_13_gram176 : Tree 12 := .split 0 0x0 1 7 (-71446237879839) box27658_13_gram177 box27658_13_gram214
private theorem box27658_13_gram176_checked : box27658_13_gram176.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram176_run box27658_13_gram176_left_eq box27658_13_gram176_right_eq box27658_13_gram177_checked box27658_13_gram214_checked

def box27658_13_gram38 : Tree 12 := .split 0 0x0 0 7 (113807947509048) box27658_13_gram39 box27658_13_gram176
private theorem box27658_13_gram38_checked : box27658_13_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram38_run box27658_13_gram38_left_eq box27658_13_gram38_right_eq box27658_13_gram39_checked box27658_13_gram176_checked

def box27658_13_gram0 : Tree 12 := .split 4 0xb1847653a1526152 1 7 (-115210183657350) box27658_13_gram1 box27658_13_gram38
private theorem box27658_13_gram0_checked : box27658_13_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_start = true :=
  Tree.checkToFrom_split_eq box27658_13_gram0_run box27658_13_gram0_left_eq box27658_13_gram0_right_eq box27658_13_gram1_checked box27658_13_gram38_checked

def box27658_13 : CoherenceTree 12 := .box box27658_13_gram0

theorem box27658_13_checked : box27658_13.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27658_13_gram0)
    box27658_13_start_eq box27658_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
