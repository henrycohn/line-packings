module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.box30328_1_gram254

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_1_gram1 : Tree 12 := .split 4 0x3120a052b0512150 0 7 (109151191377454) box30328_1_gram2 box30328_1_gram37
private theorem box30328_1_gram1_checked : box30328_1_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram1_run box30328_1_gram1_left_eq box30328_1_gram1_right_eq box30328_1_gram2_checked box30328_1_gram37_checked

def box30328_1_gram95 : Tree 12 := .split 0 0x0 5 7 (-157934932433951) box30328_1_gram96 box30328_1_gram111
private theorem box30328_1_gram95_checked : box30328_1_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram95_run box30328_1_gram95_left_eq box30328_1_gram95_right_eq box30328_1_gram96_checked box30328_1_gram111_checked

def box30328_1_gram89 : Tree 12 := .split 1 0x2150 0 7 (61648127543458) box30328_1_gram90 box30328_1_gram95
private theorem box30328_1_gram89_checked : box30328_1_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram89_run box30328_1_gram89_left_eq box30328_1_gram89_right_eq box30328_1_gram90_checked box30328_1_gram95_checked

def box30328_1_gram158 : Tree 12 := .split 0 0x0 0 5 (180405787128448) box30328_1_gram159 box30328_1_gram170
private theorem box30328_1_gram158_checked : box30328_1_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram158_run box30328_1_gram158_left_eq box30328_1_gram158_right_eq box30328_1_gram159_checked box30328_1_gram170_checked

def box30328_1_gram142 : Tree 12 := .split 1 0xa073 5 7 (-157934932433951) box30328_1_gram143 box30328_1_gram158
private theorem box30328_1_gram142_checked : box30328_1_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram126_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram142_run box30328_1_gram142_left_eq box30328_1_gram142_right_eq box30328_1_gram143_checked box30328_1_gram158_checked

def box30328_1_gram126 : Tree 12 := .split 0 0x0 0 7 (61648127543458) box30328_1_gram127 box30328_1_gram142
private theorem box30328_1_gram126_checked : box30328_1_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram126_run box30328_1_gram126_left_eq box30328_1_gram126_right_eq box30328_1_gram127_checked box30328_1_gram142_checked

def box30328_1_gram88 : Tree 12 := .split 0 0x0 0 5 (156654255211450) box30328_1_gram89 box30328_1_gram126
private theorem box30328_1_gram88_checked : box30328_1_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram88_run box30328_1_gram88_left_eq box30328_1_gram88_right_eq box30328_1_gram89_checked box30328_1_gram126_checked

def box30328_1_gram87 : Tree 12 := .split 0 0x0 5 7 (-111712545822455) box30328_1_gram88 box30328_1_gram185
private theorem box30328_1_gram87_checked : box30328_1_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram86_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram87_run box30328_1_gram87_left_eq box30328_1_gram87_right_eq box30328_1_gram88_checked box30328_1_gram185_checked

def box30328_1_gram197 : Tree 12 := .split 1 0x8073 5 7 (-157934932433951) box30328_1_gram198 box30328_1_gram211
private theorem box30328_1_gram197_checked : box30328_1_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram197_run box30328_1_gram197_left_eq box30328_1_gram197_right_eq box30328_1_gram198_checked box30328_1_gram211_checked

def box30328_1_gram196 : Tree 12 := .split 0 0x0 0 7 (156654255211450) box30328_1_gram197 box30328_1_gram228
private theorem box30328_1_gram196_checked : box30328_1_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram196_run box30328_1_gram196_left_eq box30328_1_gram196_right_eq box30328_1_gram197_checked box30328_1_gram228_checked

def box30328_1_gram195 : Tree 12 := .split 0 0x0 0 5 (156654255211450) box30328_1_gram196 box30328_1_gram237
private theorem box30328_1_gram195_checked : box30328_1_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram194_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram195_run box30328_1_gram195_left_eq box30328_1_gram195_right_eq box30328_1_gram196_checked box30328_1_gram237_checked

def box30328_1_gram194 : Tree 12 := .split 2 0xa0737230 5 7 (-111712545822455) box30328_1_gram195 box30328_1_gram254
private theorem box30328_1_gram194_checked : box30328_1_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram194_run box30328_1_gram194_left_eq box30328_1_gram194_right_eq box30328_1_gram195_checked box30328_1_gram254_checked

def box30328_1_gram86 : Tree 12 := .split 1 0x4051 0 7 (109151191377454) box30328_1_gram87 box30328_1_gram194
private theorem box30328_1_gram86_checked : box30328_1_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram86_run box30328_1_gram86_left_eq box30328_1_gram86_right_eq box30328_1_gram87_checked box30328_1_gram194_checked

def box30328_1_gram0 : Tree 12 := .split 1 0x6320 0 5 (109151191377454) box30328_1_gram1 box30328_1_gram86
private theorem box30328_1_gram0_checked : box30328_1_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_start = true :=
  Tree.checkToFrom_split_eq box30328_1_gram0_run box30328_1_gram0_left_eq box30328_1_gram0_right_eq box30328_1_gram1_checked box30328_1_gram86_checked

def box30328_1 : CoherenceTree 12 := .box box30328_1_gram0

theorem box30328_1_checked : box30328_1.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (203972601091980, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (203972601091980, 204157319045446)) (t := box30328_1_gram0)
    box30328_1_start_eq box30328_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
