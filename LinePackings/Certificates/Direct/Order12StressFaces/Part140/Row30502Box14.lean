module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.box30502_14_gram82

/-! # Gram checks for row 30502 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30502_14_gram26 : Tree 12 := .split 1 0x7120 0 5 (190297577323193) box30502_14_gram27 box30502_14_gram34
private theorem box30502_14_gram26_checked : box30502_14_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram26_run box30502_14_gram26_left_eq box30502_14_gram26_right_eq box30502_14_gram27_checked box30502_14_gram34_checked

def box30502_14_gram41 : Tree 12 := .split 3 0x819398323120 0 5 (190297577323193) box30502_14_gram42 box30502_14_gram49
private theorem box30502_14_gram41_checked : box30502_14_gram41.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram41_run box30502_14_gram41_left_eq box30502_14_gram41_right_eq box30502_14_gram42_checked box30502_14_gram49_checked

def box30502_14_gram25 : Tree 12 := .split 6 0x917571602160712060522150 2 3 (92612717514093) box30502_14_gram26 box30502_14_gram41
private theorem box30502_14_gram25_checked : box30502_14_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram25_run box30502_14_gram25_left_eq box30502_14_gram25_right_eq box30502_14_gram26_checked box30502_14_gram41_checked

def box30502_14_gram9 : Tree 12 := .split 1 0x7032 0 5 (171265732903881) box30502_14_gram10 box30502_14_gram25
private theorem box30502_14_gram9_checked : box30502_14_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram9_run box30502_14_gram9_left_eq box30502_14_gram9_right_eq box30502_14_gram10_checked box30502_14_gram25_checked

def box30502_14_gram7 : Tree 12 := .split 0 0x0 2 3 (71334599095632) box30502_14_gram8 box30502_14_gram9
private theorem box30502_14_gram7_checked : box30502_14_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram7_run box30502_14_gram7_left_eq box30502_14_gram7_right_eq box30502_14_gram8_checked box30502_14_gram9_checked

def box30502_14_gram1 : Tree 12 := .split 0 0x0 0 5 (133202044065256) box30502_14_gram2 box30502_14_gram7
private theorem box30502_14_gram1_checked : box30502_14_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram1_run box30502_14_gram1_left_eq box30502_14_gram1_right_eq box30502_14_gram2_checked box30502_14_gram7_checked

def box30502_14_gram63 : Tree 12 := .split 3 0x216060522150 2 3 (135168954351016) box30502_14_gram64 box30502_14_gram77
private theorem box30502_14_gram63_checked : box30502_14_gram63.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram63_run box30502_14_gram63_left_eq box30502_14_gram63_right_eq box30502_14_gram64_checked box30502_14_gram77_checked

def box30502_14_gram59 : Tree 12 := .split 0 0x0 0 5 (171265732903881) box30502_14_gram60 box30502_14_gram63
private theorem box30502_14_gram59_checked : box30502_14_gram59.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram59_run box30502_14_gram59_left_eq box30502_14_gram59_right_eq box30502_14_gram60_checked box30502_14_gram63_checked

def box30502_14_gram58 : Tree 12 := .split 0 0x0 2 3 (156447072769477) box30502_14_gram59 box30502_14_gram82
private theorem box30502_14_gram58_checked : box30502_14_gram58.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram58_run box30502_14_gram58_left_eq box30502_14_gram58_right_eq box30502_14_gram59_checked box30502_14_gram82_checked

def box30502_14_gram56 : Tree 12 := .split 3 0xb98698322130 0 5 (133202044065256) box30502_14_gram57 box30502_14_gram58
private theorem box30502_14_gram56_checked : box30502_14_gram56.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram56_run box30502_14_gram56_left_eq box30502_14_gram56_right_eq box30502_14_gram57_checked box30502_14_gram58_checked

def box30502_14_gram0 : Tree 12 := .split 6 0x769232979276a974b6825061 2 3 (113890835932555) box30502_14_gram1 box30502_14_gram56
private theorem box30502_14_gram0_checked : box30502_14_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_start = true :=
  Tree.checkToFrom_split_eq box30502_14_gram0_run box30502_14_gram0_left_eq box30502_14_gram0_right_eq box30502_14_gram1_checked box30502_14_gram56_checked

def box30502_14 : CoherenceTree 12 := .box box30502_14_gram0

theorem box30502_14_checked : box30502_14.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30502_14_gram0)
    box30502_14_start_eq box30502_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
