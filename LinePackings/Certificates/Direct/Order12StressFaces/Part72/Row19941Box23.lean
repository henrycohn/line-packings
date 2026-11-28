module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram175
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram189
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram218
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram311
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram312
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram344
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram347
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram391
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.box19941_23_gram422

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_23_gram36 : Tree 12 := .split 0 0x0 4 11 (48814234817367) box19941_23_gram37 box19941_23_gram48
private theorem box19941_23_gram36_checked : box19941_23_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram36_run box19941_23_gram36_left_eq box19941_23_gram36_right_eq box19941_23_gram37_checked box19941_23_gram48_checked

def box19941_23_gram12 : Tree 12 := .split 3 0xb652b052b251 3 11 (-139903880076991) box19941_23_gram13 box19941_23_gram36
private theorem box19941_23_gram12_checked : box19941_23_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram12_run box19941_23_gram12_left_eq box19941_23_gram12_right_eq box19941_23_gram13_checked box19941_23_gram36_checked

def box19941_23_gram82 : Tree 12 := .split 0 0x0 1 11 (60200440474820) box19941_23_gram83 box19941_23_gram96
private theorem box19941_23_gram82_checked : box19941_23_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram82_run box19941_23_gram82_left_eq box19941_23_gram82_right_eq box19941_23_gram83_checked box19941_23_gram96_checked

def box19941_23_gram81 : Tree 12 := .split 0 0x0 4 11 (48814234817367) box19941_23_gram82 box19941_23_gram113
private theorem box19941_23_gram81_checked : box19941_23_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram65_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram81_run box19941_23_gram81_left_eq box19941_23_gram81_right_eq box19941_23_gram82_checked box19941_23_gram113_checked

def box19941_23_gram65 : Tree 12 := .split 0 0x0 3 11 (-139903880076991) box19941_23_gram66 box19941_23_gram81
private theorem box19941_23_gram65_checked : box19941_23_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram65_run box19941_23_gram65_left_eq box19941_23_gram65_right_eq box19941_23_gram66_checked box19941_23_gram81_checked

def box19941_23_gram11 : Tree 12 := .split 0 0x0 1 11 (48814234817367) box19941_23_gram12 box19941_23_gram65
private theorem box19941_23_gram11_checked : box19941_23_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram11_run box19941_23_gram11_left_eq box19941_23_gram11_right_eq box19941_23_gram12_checked box19941_23_gram65_checked

def box19941_23_gram10 : Tree 12 := .split 0 0x0 4 11 (71586646132273) box19941_23_gram11 box19941_23_gram136
private theorem box19941_23_gram10_checked : box19941_23_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram10_run box19941_23_gram10_left_eq box19941_23_gram10_right_eq box19941_23_gram11_checked box19941_23_gram136_checked

def box19941_23_gram4 : Tree 12 := .split 0 0x0 3 11 (-162676291391896) box19941_23_gram5 box19941_23_gram10
private theorem box19941_23_gram4_checked : box19941_23_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram4_run box19941_23_gram4_left_eq box19941_23_gram4_right_eq box19941_23_gram5_checked box19941_23_gram10_checked

def box19941_23_gram163 : Tree 12 := .split 2 0xb051b731 4 11 (48814234817367) box19941_23_gram164 box19941_23_gram175
private theorem box19941_23_gram163_checked : box19941_23_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram163_run box19941_23_gram163_left_eq box19941_23_gram163_right_eq box19941_23_gram164_checked box19941_23_gram175_checked

def box19941_23_gram162 : Tree 12 := .split 0 0x0 1 11 (94359057447178) box19941_23_gram163 box19941_23_gram188
private theorem box19941_23_gram162_checked : box19941_23_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram162_run box19941_23_gram162_left_eq box19941_23_gram162_right_eq box19941_23_gram163_checked box19941_23_gram188_checked

def box19941_23_gram161 : Tree 12 := .split 0 0x0 4 11 (71586646132273) box19941_23_gram162 box19941_23_gram189
private theorem box19941_23_gram161_checked : box19941_23_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram161_run box19941_23_gram161_left_eq box19941_23_gram161_right_eq box19941_23_gram162_checked box19941_23_gram189_checked

def box19941_23_gram3 : Tree 12 := .split 0 0x0 1 11 (71586646132273) box19941_23_gram4 box19941_23_gram161
private theorem box19941_23_gram3_checked : box19941_23_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram3_run box19941_23_gram3_left_eq box19941_23_gram3_right_eq box19941_23_gram4_checked box19941_23_gram161_checked

def box19941_23_gram2 : Tree 12 := .split 0 0x0 4 11 (117131468762084) box19941_23_gram3 box19941_23_gram196
private theorem box19941_23_gram2_checked : box19941_23_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram2_run box19941_23_gram2_left_eq box19941_23_gram2_right_eq box19941_23_gram3_checked box19941_23_gram196_checked

def box19941_23_gram274 : Tree 12 := .split 0 0x0 4 11 (48814234817367) box19941_23_gram275 box19941_23_gram284
private theorem box19941_23_gram274_checked : box19941_23_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram274_run box19941_23_gram274_left_eq box19941_23_gram274_right_eq box19941_23_gram275_checked box19941_23_gram284_checked

def box19941_23_gram273 : Tree 12 := .split 1 0xb251 3 11 (-94359057447180) box19941_23_gram274 box19941_23_gram311
private theorem box19941_23_gram273_checked : box19941_23_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram273_run box19941_23_gram273_left_eq box19941_23_gram273_right_eq box19941_23_gram274_checked box19941_23_gram311_checked

def box19941_23_gram272 : Tree 12 := .split 0 0x0 1 11 (94359057447178) box19941_23_gram273 box19941_23_gram312
private theorem box19941_23_gram272_checked : box19941_23_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram272_run box19941_23_gram272_left_eq box19941_23_gram272_right_eq box19941_23_gram273_checked box19941_23_gram312_checked

def box19941_23_gram271 : Tree 12 := .split 0 0x0 4 11 (71586646132273) box19941_23_gram272 box19941_23_gram327
private theorem box19941_23_gram271_checked : box19941_23_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram217_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram271_run box19941_23_gram271_left_eq box19941_23_gram271_right_eq box19941_23_gram272_checked box19941_23_gram327_checked

def box19941_23_gram217 : Tree 12 := .split 0 0x0 1 11 (71586646132273) box19941_23_gram218 box19941_23_gram271
private theorem box19941_23_gram217_checked : box19941_23_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram217_run box19941_23_gram217_left_eq box19941_23_gram217_right_eq box19941_23_gram218_checked box19941_23_gram271_checked

def box19941_23_gram216 : Tree 12 := .split 0 0x0 3 11 (-71586646132274) box19941_23_gram217 box19941_23_gram344
private theorem box19941_23_gram216_checked : box19941_23_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram216_run box19941_23_gram216_left_eq box19941_23_gram216_right_eq box19941_23_gram217_checked box19941_23_gram344_checked

def box19941_23_gram215 : Tree 12 := .split 0 0x0 4 11 (117131468762084) box19941_23_gram216 box19941_23_gram347
private theorem box19941_23_gram215_checked : box19941_23_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram215_run box19941_23_gram215_left_eq box19941_23_gram215_right_eq box19941_23_gram216_checked box19941_23_gram347_checked

def box19941_23_gram1 : Tree 12 := .split 27 0x657163206120421072536052753260325021823021303210215321303210215321303210215321303210215321303210215321303210 3 11 (-117131468762085) box19941_23_gram2 box19941_23_gram215
private theorem box19941_23_gram1_checked : box19941_23_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram1_run box19941_23_gram1_left_eq box19941_23_gram1_right_eq box19941_23_gram2_checked box19941_23_gram215_checked

def box19941_23_gram390 : Tree 12 := .split 29 0x6571213061204210321072536153215360526032b251502121306320321021536052502121303210215321303210215321303210215321303210 4 11 (117131468762084) box19941_23_gram391 box19941_23_gram422
private theorem box19941_23_gram390_checked : box19941_23_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram390_run box19941_23_gram390_left_eq box19941_23_gram390_right_eq box19941_23_gram391_checked box19941_23_gram422_checked

def box19941_23_gram0 : Tree 12 := .split 12 0x213032102153321021532130321021534371753121303210 1 11 (117131468762084) box19941_23_gram1 box19941_23_gram390
private theorem box19941_23_gram0_checked : box19941_23_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_start = true :=
  Tree.checkToFrom_split_eq box19941_23_gram0_run box19941_23_gram0_left_eq box19941_23_gram0_right_eq box19941_23_gram1_checked box19941_23_gram390_checked

def box19941_23 : CoherenceTree 12 := .box box19941_23_gram0

theorem box19941_23_checked : box19941_23.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (208036396068240, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (208036396068240, 208221114021707)) (t := box19941_23_gram0)
    box19941_23_start_eq box19941_23_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
