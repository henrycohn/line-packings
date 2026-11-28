module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15.box17549_15_gram80

/-! # Gram checks for row 17549 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_15_gram6 : Tree 12 := .split 1 0x5310 1 2 (61567976695786) box17549_15_gram7 box17549_15_gram18
private theorem box17549_15_gram6_checked : box17549_15_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_15_gram6_run box17549_15_gram6_left_eq box17549_15_gram6_right_eq box17549_15_gram7_checked box17549_15_gram18_checked

def box17549_15_gram40 : Tree 12 := .split 4 0xb1544251b5215310 1 2 (78089475265736) box17549_15_gram41 box17549_15_gram50
private theorem box17549_15_gram40_checked : box17549_15_gram40.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box17549_15_gram40_run box17549_15_gram40_left_eq box17549_15_gram40_right_eq box17549_15_gram41_checked box17549_15_gram50_checked

def box17549_15_gram61 : Tree 12 := .split 6 0x732171207032853143213210 1 5 (198412838447148) box17549_15_gram62 box17549_15_gram69
private theorem box17549_15_gram61_checked : box17549_15_gram61.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram61_run box17549_15_gram61_left_eq box17549_15_gram61_right_eq box17549_15_gram62_checked box17549_15_gram69_checked

def box17549_15_gram57 : Tree 12 := .split 3 0x531042515021 1 2 (78089475265736) box17549_15_gram58 box17549_15_gram61
private theorem box17549_15_gram57_checked : box17549_15_gram57.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram57_run box17549_15_gram57_left_eq box17549_15_gram57_right_eq box17549_15_gram58_checked box17549_15_gram61_checked

def box17549_15_gram39 : Tree 12 := .split 0 0x0 1 5 (187705735890370) box17549_15_gram40 box17549_15_gram57
private theorem box17549_15_gram39_checked : box17549_15_gram39.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram39_run box17549_15_gram39_left_eq box17549_15_gram39_right_eq box17549_15_gram40_checked box17549_15_gram57_checked

def box17549_15_gram29 : Tree 12 := .split 0 0x0 1 2 (62919369093502) box17549_15_gram30 box17549_15_gram39
private theorem box17549_15_gram29_checked : box17549_15_gram29.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram29_run box17549_15_gram29_left_eq box17549_15_gram29_right_eq box17549_15_gram30_checked box17549_15_gram39_checked

def box17549_15_gram5 : Tree 12 := .split 2 0x40313210 1 5 (165712614131302) box17549_15_gram6 box17549_15_gram29
private theorem box17549_15_gram5_checked : box17549_15_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_15_gram5_run box17549_15_gram5_left_eq box17549_15_gram5_right_eq box17549_15_gram6_checked box17549_15_gram29_checked

def box17549_15_gram74 : Tree 12 := .split 0 0x0 1 5 (189994217191998) box17549_15_gram75 box17549_15_gram80
private theorem box17549_15_gram74_checked : box17549_15_gram74.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram74_run box17549_15_gram74_left_eq box17549_15_gram74_right_eq box17549_15_gram75_checked box17549_15_gram80_checked

def box17549_15_gram72 : Tree 12 := .split 35 0x732143212130712032108132703282b18231213032102130321021303210426564b221303210426551626452615221303210426564b261b221303210426564b2213053203210 1 5 (170289576734557) box17549_15_gram73 box17549_15_gram74
private theorem box17549_15_gram72_checked : box17549_15_gram72.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram72_run box17549_15_gram72_left_eq box17549_15_gram72_right_eq box17549_15_gram73_checked box17549_15_gram74_checked

def box17549_15_gram4 : Tree 12 := .split 0 0x0 1 2 (93259581437970) box17549_15_gram5 box17549_15_gram72
private theorem box17549_15_gram4_checked : box17549_15_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_15_gram4_run box17549_15_gram4_left_eq box17549_15_gram4_right_eq box17549_15_gram5_checked box17549_15_gram72_checked

def box17549_15_gram0 : Tree 12 := .split 1 0x97a5 1 5 (121726370613165) box17549_15_gram1 box17549_15_gram4
private theorem box17549_15_gram0_checked : box17549_15_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_15_start = true :=
  Tree.checkToFrom_split_eq box17549_15_gram0_run box17549_15_gram0_left_eq box17549_15_gram0_right_eq box17549_15_gram1_checked box17549_15_gram4_checked

def box17549_15 : CoherenceTree 12 := .box box17549_15_gram0

theorem box17549_15_checked : box17549_15.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17549_15_gram0)
    box17549_15_start_eq box17549_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
