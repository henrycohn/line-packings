module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.box21995_6_gram136

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_6_gram20 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box21995_6_gram21 box21995_6_gram30
private theorem box21995_6_gram20_checked : box21995_6_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram20_run box21995_6_gram20_left_eq box21995_6_gram20_right_eq box21995_6_gram21_checked box21995_6_gram30_checked

def box21995_6_gram69 : Tree 12 := .split 0 0x0 1 11 (101574657136443) box21995_6_gram70 box21995_6_gram85
private theorem box21995_6_gram69_checked : box21995_6_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram69_run box21995_6_gram69_left_eq box21995_6_gram69_right_eq box21995_6_gram70_checked box21995_6_gram85_checked

def box21995_6_gram55 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box21995_6_gram56 box21995_6_gram69
private theorem box21995_6_gram55_checked : box21995_6_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram55_run box21995_6_gram55_left_eq box21995_6_gram55_right_eq box21995_6_gram56_checked box21995_6_gram69_checked

def box21995_6_gram19 : Tree 12 := .split 0 0x0 1 11 (89930292986377) box21995_6_gram20 box21995_6_gram55
private theorem box21995_6_gram19_checked : box21995_6_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram19_run box21995_6_gram19_left_eq box21995_6_gram19_right_eq box21995_6_gram20_checked box21995_6_gram55_checked

def box21995_6_gram17 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box21995_6_gram18 box21995_6_gram19
private theorem box21995_6_gram17_checked : box21995_6_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram17_run box21995_6_gram17_left_eq box21995_6_gram17_right_eq box21995_6_gram18_checked box21995_6_gram19_checked

def box21995_6_gram1 : Tree 12 := .split 8 0x50212130321021532130321021533210 1 11 (66641564686244) box21995_6_gram2 box21995_6_gram17
private theorem box21995_6_gram1_checked : box21995_6_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram1_run box21995_6_gram1_left_eq box21995_6_gram1_right_eq box21995_6_gram2_checked box21995_6_gram17_checked

def box21995_6_gram103 : Tree 12 := .split 0 0x0 1 11 (136507749586643) box21995_6_gram104 box21995_6_gram129
private theorem box21995_6_gram103_checked : box21995_6_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram103_run box21995_6_gram103_left_eq box21995_6_gram103_right_eq box21995_6_gram104_checked box21995_6_gram129_checked

def box21995_6_gram101 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box21995_6_gram102 box21995_6_gram103
private theorem box21995_6_gram101_checked : box21995_6_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram100_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram101_run box21995_6_gram101_left_eq box21995_6_gram101_right_eq box21995_6_gram102_checked box21995_6_gram103_checked

def box21995_6_gram100 : Tree 12 := .split 8 0x50212130321021303210215332102153 1 11 (159796477886776) box21995_6_gram101 box21995_6_gram136
private theorem box21995_6_gram100_checked : box21995_6_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram100_run box21995_6_gram100_left_eq box21995_6_gram100_right_eq box21995_6_gram101_checked box21995_6_gram136_checked

def box21995_6_gram0 : Tree 12 := .split 15 0x718571207032805150212130321021532130321073852153946021303210 1 11 (113219021286510) box21995_6_gram1 box21995_6_gram100
private theorem box21995_6_gram0_checked : box21995_6_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_start = true :=
  Tree.checkToFrom_split_eq box21995_6_gram0_run box21995_6_gram0_left_eq box21995_6_gram0_right_eq box21995_6_gram1_checked box21995_6_gram100_checked

def box21995_6 : CoherenceTree 12 := .box box21995_6_gram0

theorem box21995_6_checked : box21995_6.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21995_6_gram0)
    box21995_6_start_eq box21995_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
