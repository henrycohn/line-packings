module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.box21995_7_gram168

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_7_gram26 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box21995_7_gram27 box21995_7_gram42
private theorem box21995_7_gram26_checked : box21995_7_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram26_run box21995_7_gram26_left_eq box21995_7_gram26_right_eq box21995_7_gram27_checked box21995_7_gram42_checked

def box21995_7_gram91 : Tree 12 := .split 0 0x0 1 11 (102345187875803) box21995_7_gram92 box21995_7_gram107
private theorem box21995_7_gram91_checked : box21995_7_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram91_run box21995_7_gram91_left_eq box21995_7_gram91_right_eq box21995_7_gram92_checked box21995_7_gram107_checked

def box21995_7_gram69 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box21995_7_gram70 box21995_7_gram91
private theorem box21995_7_gram69_checked : box21995_7_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram69_run box21995_7_gram69_left_eq box21995_7_gram69_right_eq box21995_7_gram70_checked box21995_7_gram91_checked

def box21995_7_gram25 : Tree 12 := .split 0 0x0 1 11 (90745389818228) box21995_7_gram26 box21995_7_gram69
private theorem box21995_7_gram25_checked : box21995_7_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram25_run box21995_7_gram25_left_eq box21995_7_gram25_right_eq box21995_7_gram26_checked box21995_7_gram69_checked

def box21995_7_gram23 : Tree 12 := .split 0 0x0 0 5 (163724394007018) box21995_7_gram24 box21995_7_gram25
private theorem box21995_7_gram23_checked : box21995_7_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram23_run box21995_7_gram23_left_eq box21995_7_gram23_right_eq box21995_7_gram24_checked box21995_7_gram25_checked

def box21995_7_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (67545793703079) box21995_7_gram2 box21995_7_gram23
private theorem box21995_7_gram1_checked : box21995_7_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram1_run box21995_7_gram1_left_eq box21995_7_gram1_right_eq box21995_7_gram2_checked box21995_7_gram23_checked

def box21995_7_gram126 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box21995_7_gram127 box21995_7_gram138
private theorem box21995_7_gram126_checked : box21995_7_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram125_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram126_run box21995_7_gram126_left_eq box21995_7_gram126_right_eq box21995_7_gram127_checked box21995_7_gram138_checked

def box21995_7_gram125 : Tree 12 := .split 0 0x0 1 11 (137144582048527) box21995_7_gram126 box21995_7_gram159
private theorem box21995_7_gram125_checked : box21995_7_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram125_run box21995_7_gram125_left_eq box21995_7_gram125_right_eq box21995_7_gram126_checked box21995_7_gram159_checked

def box21995_7_gram123 : Tree 12 := .split 0 0x0 0 5 (163724394007018) box21995_7_gram124 box21995_7_gram125
private theorem box21995_7_gram123_checked : box21995_7_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram122_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram123_run box21995_7_gram123_left_eq box21995_7_gram123_right_eq box21995_7_gram124_checked box21995_7_gram125_checked

def box21995_7_gram122 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (160344178163677) box21995_7_gram123 box21995_7_gram168
private theorem box21995_7_gram122_checked : box21995_7_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram122_run box21995_7_gram122_left_eq box21995_7_gram122_right_eq box21995_7_gram123_checked box21995_7_gram168_checked

def box21995_7_gram0 : Tree 12 := .split 16 0x7185712021537032213032102153805150212130321073852153946021303210 1 11 (113944985933378) box21995_7_gram1 box21995_7_gram122
private theorem box21995_7_gram0_checked : box21995_7_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_start = true :=
  Tree.checkToFrom_split_eq box21995_7_gram0_run box21995_7_gram0_left_eq box21995_7_gram0_right_eq box21995_7_gram1_checked box21995_7_gram122_checked

def box21995_7 : CoherenceTree 12 := .box box21995_7_gram0

theorem box21995_7_checked : box21995_7.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21995_7_gram0)
    box21995_7_start_eq box21995_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
