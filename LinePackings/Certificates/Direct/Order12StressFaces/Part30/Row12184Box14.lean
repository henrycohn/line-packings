module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.box12184_14_gram118

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_14_gram27 : Tree 12 := .split 1 0x2170 0 5 (186760539307031) box12184_14_gram28 box12184_14_gram39
private theorem box12184_14_gram27_checked : box12184_14_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram27_run box12184_14_gram27_left_eq box12184_14_gram27_right_eq box12184_14_gram28_checked box12184_14_gram39_checked

def box12184_14_gram23 : Tree 12 := .split 2 0xa0526052 0 7 (76870494558632) box12184_14_gram24 box12184_14_gram27
private theorem box12184_14_gram23_checked : box12184_14_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram23_run box12184_14_gram23_left_eq box12184_14_gram23_right_eq box12184_14_gram24_checked box12184_14_gram27_checked

def box12184_14_gram17 : Tree 12 := .split 0 0x0 0 5 (164191656871557) box12184_14_gram18 box12184_14_gram23
private theorem box12184_14_gram17_checked : box12184_14_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram17_run box12184_14_gram17_left_eq box12184_14_gram17_right_eq box12184_14_gram18_checked box12184_14_gram23_checked

def box12184_14_gram71 : Tree 12 := .split 0 0x0 0 5 (141622774436082) box12184_14_gram72 box12184_14_gram83
private theorem box12184_14_gram71_checked : box12184_14_gram71.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram71_run box12184_14_gram71_left_eq box12184_14_gram71_right_eq box12184_14_gram72_checked box12184_14_gram83_checked

def box12184_14_gram55 : Tree 12 := .split 0 0x0 0 7 (165176446014548) box12184_14_gram56 box12184_14_gram71
private theorem box12184_14_gram55_checked : box12184_14_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram55_run box12184_14_gram55_left_eq box12184_14_gram55_right_eq box12184_14_gram56_checked box12184_14_gram71_checked

def box12184_14_gram91 : Tree 12 := .split 0 0x0 0 5 (186760539307031) box12184_14_gram92 box12184_14_gram111
private theorem box12184_14_gram91_checked : box12184_14_gram91.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram91_run box12184_14_gram91_left_eq box12184_14_gram91_right_eq box12184_14_gram92_checked box12184_14_gram111_checked

def box12184_14_gram90 : Tree 12 := .split 0 0x0 0 7 (161659985086076) box12184_14_gram91 box12184_14_gram118
private theorem box12184_14_gram90_checked : box12184_14_gram90.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram90_run box12184_14_gram90_left_eq box12184_14_gram90_right_eq box12184_14_gram91_checked box12184_14_gram118_checked

def box12184_14_gram54 : Tree 12 := .split 0 0x0 0 5 (164191656871557) box12184_14_gram55 box12184_14_gram90
private theorem box12184_14_gram54_checked : box12184_14_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram54_run box12184_14_gram54_left_eq box12184_14_gram54_right_eq box12184_14_gram55_checked box12184_14_gram90_checked

def box12184_14_gram16 : Tree 12 := .split 2 0xa0526052 0 7 (121023470286590) box12184_14_gram17 box12184_14_gram54
private theorem box12184_14_gram16_checked : box12184_14_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram16_run box12184_14_gram16_left_eq box12184_14_gram16_right_eq box12184_14_gram17_checked box12184_14_gram54_checked

def box12184_14_gram0 : Tree 12 := .split 12 0x32102130321065b2213072bab3a853a7a2b582b5b26587a3 0 5 (119053892000608) box12184_14_gram1 box12184_14_gram16
private theorem box12184_14_gram0_checked : box12184_14_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_start = true :=
  Tree.checkToFrom_split_eq box12184_14_gram0_run box12184_14_gram0_left_eq box12184_14_gram0_right_eq box12184_14_gram1_checked box12184_14_gram16_checked

def box12184_14 : CoherenceTree 12 := .box box12184_14_gram0

theorem box12184_14_checked : box12184_14.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12184_14_gram0)
    box12184_14_start_eq box12184_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
