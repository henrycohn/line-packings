module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram304
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram320
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram335
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram352
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram353
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.box30328_12_gram370

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_12_gram3 : Tree 12 := .split 0 0x0 0 5 (66595385197877) box30328_12_gram4 box30328_12_gram11
private theorem box30328_12_gram3_checked : box30328_12_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram3_run box30328_12_gram3_left_eq box30328_12_gram3_right_eq box30328_12_gram4_checked box30328_12_gram11_checked

def box30328_12_gram2 : Tree 12 := .split 0 0x0 5 7 (-118009748988715) box30328_12_gram3 box30328_12_gram46
private theorem box30328_12_gram2_checked : box30328_12_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram2_run box30328_12_gram2_left_eq box30328_12_gram2_right_eq box30328_12_gram3_checked box30328_12_gram46_checked

def box30328_12_gram49 : Tree 12 := .split 2 0xa0737230 5 7 (-118009748988715) box30328_12_gram50 box30328_12_gram89
private theorem box30328_12_gram49_checked : box30328_12_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram49_run box30328_12_gram49_left_eq box30328_12_gram49_right_eq box30328_12_gram50_checked box30328_12_gram89_checked

def box30328_12_gram1 : Tree 12 := .split 1 0xb051 0 7 (113126662309777) box30328_12_gram2 box30328_12_gram49
private theorem box30328_12_gram1_checked : box30328_12_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram1_run box30328_12_gram1_left_eq box30328_12_gram1_right_eq box30328_12_gram2_checked box30328_12_gram49_checked

def box30328_12_gram124 : Tree 12 := .split 1 0x7230 0 5 (136392300865726) box30328_12_gram125 box30328_12_gram142
private theorem box30328_12_gram124_checked : box30328_12_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram124_run box30328_12_gram124_left_eq box30328_12_gram124_right_eq box30328_12_gram125_checked box30328_12_gram142_checked

def box30328_12_gram112 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 7 (89861023753827) box30328_12_gram113 box30328_12_gram124
private theorem box30328_12_gram112_checked : box30328_12_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram112_run box30328_12_gram112_left_eq box30328_12_gram112_right_eq box30328_12_gram113_checked box30328_12_gram124_checked

def box30328_12_gram111 : Tree 12 := .split 0 0x0 5 7 (-162099482761146) box30328_12_gram112 box30328_12_gram155
private theorem box30328_12_gram111_checked : box30328_12_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram99_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram111_run box30328_12_gram111_left_eq box30328_12_gram111_right_eq box30328_12_gram112_checked box30328_12_gram155_checked

def box30328_12_gram99 : Tree 12 := .split 1 0x2150 0 7 (66595385197877) box30328_12_gram100 box30328_12_gram111
private theorem box30328_12_gram99_checked : box30328_12_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram99_run box30328_12_gram99_left_eq box30328_12_gram99_right_eq box30328_12_gram100_checked box30328_12_gram111_checked

def box30328_12_gram177 : Tree 12 := .split 0 0x0 5 7 (-162099482761146) box30328_12_gram178 box30328_12_gram193
private theorem box30328_12_gram177_checked : box30328_12_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram176_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram177_run box30328_12_gram177_left_eq box30328_12_gram177_right_eq box30328_12_gram178_checked box30328_12_gram193_checked

def box30328_12_gram254 : Tree 12 := .split 2 0xb2512150 0 7 (89861023753827) box30328_12_gram255 box30328_12_gram268
private theorem box30328_12_gram254_checked : box30328_12_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram254_run box30328_12_gram254_left_eq box30328_12_gram254_right_eq box30328_12_gram255_checked box30328_12_gram268_checked

def box30328_12_gram232 : Tree 12 := .split 0 0x0 0 5 (182923577977626) box30328_12_gram233 box30328_12_gram254
private theorem box30328_12_gram232_checked : box30328_12_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram210_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram232_run box30328_12_gram232_left_eq box30328_12_gram232_right_eq box30328_12_gram233_checked box30328_12_gram254_checked

def box30328_12_gram210 : Tree 12 := .split 1 0xa073 5 7 (-162099482761146) box30328_12_gram211 box30328_12_gram232
private theorem box30328_12_gram210_checked : box30328_12_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram176_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram210_run box30328_12_gram210_left_eq box30328_12_gram210_right_eq box30328_12_gram211_checked box30328_12_gram232_checked

def box30328_12_gram176 : Tree 12 := .split 0 0x0 0 7 (66595385197877) box30328_12_gram177 box30328_12_gram210
private theorem box30328_12_gram176_checked : box30328_12_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram98_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram176_run box30328_12_gram176_left_eq box30328_12_gram176_right_eq box30328_12_gram177_checked box30328_12_gram210_checked

def box30328_12_gram98 : Tree 12 := .split 0 0x0 0 5 (159657939421676) box30328_12_gram99 box30328_12_gram176
private theorem box30328_12_gram98_checked : box30328_12_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram98_run box30328_12_gram98_left_eq box30328_12_gram98_right_eq box30328_12_gram99_checked box30328_12_gram176_checked

def box30328_12_gram97 : Tree 12 := .split 0 0x0 5 7 (-118009748988715) box30328_12_gram98 box30328_12_gram277
private theorem box30328_12_gram97_checked : box30328_12_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram97_run box30328_12_gram97_left_eq box30328_12_gram97_right_eq box30328_12_gram98_checked box30328_12_gram277_checked

def box30328_12_gram319 : Tree 12 := .split 1 0x65a7 0 5 (136392300865726) box30328_12_gram320 box30328_12_gram335
private theorem box30328_12_gram319_checked : box30328_12_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram303_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram319_run box30328_12_gram319_left_eq box30328_12_gram319_right_eq box30328_12_gram320_checked box30328_12_gram335_checked

def box30328_12_gram303 : Tree 12 := .split 1 0x8073 5 7 (-162099482761146) box30328_12_gram304 box30328_12_gram319
private theorem box30328_12_gram303_checked : box30328_12_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram302_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram303_run box30328_12_gram303_left_eq box30328_12_gram303_right_eq box30328_12_gram304_checked box30328_12_gram319_checked

def box30328_12_gram302 : Tree 12 := .split 0 0x0 0 7 (159657939421676) box30328_12_gram303 box30328_12_gram352
private theorem box30328_12_gram302_checked : box30328_12_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram301_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram302_run box30328_12_gram302_left_eq box30328_12_gram302_right_eq box30328_12_gram303_checked box30328_12_gram352_checked

def box30328_12_gram301 : Tree 12 := .split 1 0x72a5 0 5 (159657939421676) box30328_12_gram302 box30328_12_gram353
private theorem box30328_12_gram301_checked : box30328_12_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram301_run box30328_12_gram301_left_eq box30328_12_gram301_right_eq box30328_12_gram302_checked box30328_12_gram353_checked

def box30328_12_gram300 : Tree 12 := .split 2 0xa0737230 5 7 (-118009748988715) box30328_12_gram301 box30328_12_gram370
private theorem box30328_12_gram300_checked : box30328_12_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram300_run box30328_12_gram300_left_eq box30328_12_gram300_right_eq box30328_12_gram301_checked box30328_12_gram370_checked

def box30328_12_gram96 : Tree 12 := .split 1 0xa052 0 7 (113126662309777) box30328_12_gram97 box30328_12_gram300
private theorem box30328_12_gram96_checked : box30328_12_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram96_run box30328_12_gram96_left_eq box30328_12_gram96_right_eq box30328_12_gram97_checked box30328_12_gram300_checked

def box30328_12_gram0 : Tree 12 := .split 1 0x6320 0 5 (113126662309777) box30328_12_gram1 box30328_12_gram96
private theorem box30328_12_gram0_checked : box30328_12_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_start = true :=
  Tree.checkToFrom_split_eq box30328_12_gram0_run box30328_12_gram0_left_eq box30328_12_gram0_right_eq box30328_12_gram1_checked box30328_12_gram96_checked

def box30328_12 : CoherenceTree 12 := .box box30328_12_gram0

theorem box30328_12_checked : box30328_12.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (206004498580110, 206189216533576) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206189216533576)) (t := box30328_12_gram0)
    box30328_12_start_eq box30328_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
