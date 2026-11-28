module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15.box30502_15_gram88

/-! # Gram checks for row 30502 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_15_gram36 : Tree 12 := .split 17 0x81b2b182b6218160812081939863216076203120917597536352b152605221505320 2 3 (82433318673010) box30502_15_gram37 box30502_15_gram40
private theorem box30502_15_gram36_checked : box30502_15_gram36.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram36_run box30502_15_gram36_left_eq box30502_15_gram36_right_eq box30502_15_gram37_checked box30502_15_gram40_checked

def box30502_15_gram28 : Tree 12 := .split 2 0x71607032 0 5 (190735248052028) box30502_15_gram29 box30502_15_gram36
private theorem box30502_15_gram28_checked : box30502_15_gram28.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram28_run box30502_15_gram28_left_eq box30502_15_gram28_right_eq box30502_15_gram29_checked box30502_15_gram36_checked

def box30502_15_gram55 : Tree 12 := .split 6 0x21608120b082b05260522150 2 3 (103456097360774) box30502_15_gram56 box30502_15_gram59
private theorem box30502_15_gram55_checked : box30502_15_gram55.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram55_run box30502_15_gram55_left_eq box30502_15_gram55_right_eq box30502_15_gram56_checked box30502_15_gram59_checked

def box30502_15_gram47 : Tree 12 := .split 3 0x819398323120 0 5 (190735248052028) box30502_15_gram48 box30502_15_gram55
private theorem box30502_15_gram47_checked : box30502_15_gram47.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram47_run box30502_15_gram47_left_eq box30502_15_gram47_right_eq box30502_15_gram48_checked box30502_15_gram55_checked

def box30502_15_gram27 : Tree 12 := .split 5 0x91757160216071206052 2 3 (92944708016892) box30502_15_gram28 box30502_15_gram47
private theorem box30502_15_gram27_checked : box30502_15_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram27_run box30502_15_gram27_left_eq box30502_15_gram27_right_eq box30502_15_gram28_checked box30502_15_gram47_checked

def box30502_15_gram9 : Tree 12 := .split 1 0x7032 0 5 (171771638454617) box30502_15_gram10 box30502_15_gram27
private theorem box30502_15_gram9_checked : box30502_15_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram9_run box30502_15_gram9_left_eq box30502_15_gram9_right_eq box30502_15_gram10_checked box30502_15_gram27_checked

def box30502_15_gram7 : Tree 12 := .split 0 0x0 2 3 (71921929329129) box30502_15_gram8 box30502_15_gram9
private theorem box30502_15_gram7_checked : box30502_15_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram7_run box30502_15_gram7_left_eq box30502_15_gram7_right_eq box30502_15_gram8_checked box30502_15_gram9_checked

def box30502_15_gram1 : Tree 12 := .split 0 0x0 0 5 (133844419259796) box30502_15_gram2 box30502_15_gram7
private theorem box30502_15_gram1_checked : box30502_15_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram1_run box30502_15_gram1_left_eq box30502_15_gram1_right_eq box30502_15_gram2_checked box30502_15_gram7_checked

def box30502_15_gram70 : Tree 12 := .split 5 0x81939175712070323120 0 5 (190735248052028) box30502_15_gram71 box30502_15_gram76
private theorem box30502_15_gram70_checked : box30502_15_gram70.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram70_run box30502_15_gram70_left_eq box30502_15_gram70_right_eq box30502_15_gram71_checked box30502_15_gram76_checked

def box30502_15_gram69 : Tree 12 := .split 3 0x216060522150 2 3 (134990265392419) box30502_15_gram70 box30502_15_gram83
private theorem box30502_15_gram69_checked : box30502_15_gram69.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram69_run box30502_15_gram69_left_eq box30502_15_gram69_right_eq box30502_15_gram70_checked box30502_15_gram83_checked

def box30502_15_gram65 : Tree 12 := .split 1 0x9283 0 5 (171771638454617) box30502_15_gram66 box30502_15_gram69
private theorem box30502_15_gram65_checked : box30502_15_gram65.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box30502_15_gram65_run box30502_15_gram65_left_eq box30502_15_gram65_right_eq box30502_15_gram66_checked box30502_15_gram69_checked

def box30502_15_gram64 : Tree 12 := .split 0 0x0 2 3 (156013044080183) box30502_15_gram65 box30502_15_gram88
private theorem box30502_15_gram64_checked : box30502_15_gram64.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram64_run box30502_15_gram64_left_eq box30502_15_gram64_right_eq box30502_15_gram65_checked box30502_15_gram88_checked

def box30502_15_gram62 : Tree 12 := .split 3 0xb98698322130 0 5 (133844419259796) box30502_15_gram63 box30502_15_gram64
private theorem box30502_15_gram62_checked : box30502_15_gram62.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_15_gram62_run box30502_15_gram62_left_eq box30502_15_gram62_right_eq box30502_15_gram63_checked box30502_15_gram64_checked

def box30502_15_gram0 : Tree 12 := .split 6 0x76929276a974b68250613260 2 3 (113967486704656) box30502_15_gram1 box30502_15_gram62
private theorem box30502_15_gram0_checked : box30502_15_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_15_start = true :=
  Tree.checkToFrom_split_eq box30502_15_gram0_run box30502_15_gram0_left_eq box30502_15_gram0_right_eq box30502_15_gram1_checked box30502_15_gram62_checked

def box30502_15 : CoherenceTree 12 := .box box30502_15_gram0

theorem box30502_15_checked : box30502_15.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30502_15_gram0)
    box30502_15_start_eq box30502_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
