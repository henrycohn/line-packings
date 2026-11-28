module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.box30498_13_gram178

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_13_gram13 : Tree 12 := .split 2 0x65a776a2 5 10 (45020725261169) box30498_13_gram14 box30498_13_gram21
private theorem box30498_13_gram13_checked : box30498_13_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram13_run box30498_13_gram13_left_eq box30498_13_gram13_right_eq box30498_13_gram14_checked box30498_13_gram21_checked

def box30498_13_gram5 : Tree 12 := .split 0 0x0 2 10 (-93328210768595) box30498_13_gram6 box30498_13_gram13
private theorem box30498_13_gram5_checked : box30498_13_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram5_run box30498_13_gram5_left_eq box30498_13_gram5_right_eq box30498_13_gram6_checked box30498_13_gram13_checked

def box30498_13_gram55 : Tree 12 := .split 3 0x876265a775a2 2 10 (-82387224324217) box30498_13_gram56 box30498_13_gram63
private theorem box30498_13_gram55_checked : box30498_13_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram55_run box30498_13_gram55_left_eq box30498_13_gram55_right_eq box30498_13_gram56_checked box30498_13_gram63_checked

def box30498_13_gram77 : Tree 12 := .split 3 0x65a775a2a072 5 10 (88366808158271) box30498_13_gram78 box30498_13_gram85
private theorem box30498_13_gram77_checked : box30498_13_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram77_run box30498_13_gram77_left_eq box30498_13_gram77_right_eq box30498_13_gram78_checked box30498_13_gram85_checked

def box30498_13_gram96 : Tree 12 := .split 3 0x65a742a775a2 5 10 (88366808158271) box30498_13_gram97 box30498_13_gram108
private theorem box30498_13_gram96_checked : box30498_13_gram96.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram96_run box30498_13_gram96_left_eq box30498_13_gram96_right_eq box30498_13_gram97_checked box30498_13_gram108_checked

def box30498_13_gram76 : Tree 12 := .split 3 0xb7628762b2a5 2 10 (-82387224324217) box30498_13_gram77 box30498_13_gram96
private theorem box30498_13_gram76_checked : box30498_13_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram76_run box30498_13_gram76_left_eq box30498_13_gram76_right_eq box30498_13_gram77_checked box30498_13_gram96_checked

def box30498_13_gram54 : Tree 12 := .split 1 0x76a2 5 10 (79697591578851) box30498_13_gram55 box30498_13_gram76
private theorem box30498_13_gram54_checked : box30498_13_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram54_run box30498_13_gram54_left_eq box30498_13_gram54_right_eq box30498_13_gram55_checked box30498_13_gram76_checked

def box30498_13_gram34 : Tree 12 := .split 0 0x0 2 10 (-93328210768595) box30498_13_gram35 box30498_13_gram54
private theorem box30498_13_gram34_checked : box30498_13_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram34_run box30498_13_gram34_left_eq box30498_13_gram34_right_eq box30498_13_gram35_checked box30498_13_gram54_checked

def box30498_13_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (62359158420010) box30498_13_gram5 box30498_13_gram34
private theorem box30498_13_gram4_checked : box30498_13_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram4_run box30498_13_gram4_left_eq box30498_13_gram4_right_eq box30498_13_gram5_checked box30498_13_gram34_checked

def box30498_13_gram3 : Tree 12 := .split 0 0x0 2 10 (-71446237879839) box30498_13_gram4 box30498_13_gram123
private theorem box30498_13_gram3_checked : box30498_13_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram3_run box30498_13_gram3_left_eq box30498_13_gram3_right_eq box30498_13_gram4_checked box30498_13_gram123_checked

def box30498_13_gram139 : Tree 12 := .split 2 0x876276a2 5 10 (104561538373971) box30498_13_gram140 box30498_13_gram155
private theorem box30498_13_gram139_checked : box30498_13_gram139.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram129_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram139_run box30498_13_gram139_left_eq box30498_13_gram139_right_eq box30498_13_gram140_checked box30498_13_gram155_checked

def box30498_13_gram129 : Tree 12 := .split 0 0x0 2 10 (-82387224324217) box30498_13_gram130 box30498_13_gram139
private theorem box30498_13_gram129_checked : box30498_13_gram129.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram128_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram129_run box30498_13_gram129_left_eq box30498_13_gram129_right_eq box30498_13_gram130_checked box30498_13_gram139_checked

def box30498_13_gram128 : Tree 12 := .split 1 0x92a7 5 10 (112087052010251) box30498_13_gram129 box30498_13_gram168
private theorem box30498_13_gram128_checked : box30498_13_gram128.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram126_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram128_run box30498_13_gram128_left_eq box30498_13_gram128_right_eq box30498_13_gram129_checked box30498_13_gram168_checked

def box30498_13_gram126 : Tree 12 := .split 0 0x0 2 10 (-93328210768595) box30498_13_gram127 box30498_13_gram128
private theorem box30498_13_gram126_checked : box30498_13_gram126.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram125_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram126_run box30498_13_gram126_left_eq box30498_13_gram126_right_eq box30498_13_gram127_checked box30498_13_gram128_checked

def box30498_13_gram125 : Tree 12 := .split 3 0x70a676a2a082 5 10 (127138079282811) box30498_13_gram126 box30498_13_gram177
private theorem box30498_13_gram125_checked : box30498_13_gram125.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram125_run box30498_13_gram125_left_eq box30498_13_gram125_right_eq box30498_13_gram126_checked box30498_13_gram177_checked

def box30498_13_gram124 : Tree 12 := .split 1 0xb7a5 2 10 (-71446237879839) box30498_13_gram125 box30498_13_gram178
private theorem box30498_13_gram124_checked : box30498_13_gram124.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram124_run box30498_13_gram124_left_eq box30498_13_gram124_right_eq box30498_13_gram125_checked box30498_13_gram178_checked

def box30498_13_gram2 : Tree 12 := .split 1 0xa062 5 10 (97036024737692) box30498_13_gram3 box30498_13_gram124
private theorem box30498_13_gram2_checked : box30498_13_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram2_run box30498_13_gram2_left_eq box30498_13_gram2_right_eq box30498_13_gram3_checked box30498_13_gram124_checked

def box30498_13_gram0 : Tree 12 := .split 4 0x5497a397a2866082 2 10 (-115210183657350) box30498_13_gram1 box30498_13_gram2
private theorem box30498_13_gram0_checked : box30498_13_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_start = true :=
  Tree.checkToFrom_split_eq box30498_13_gram0_run box30498_13_gram0_left_eq box30498_13_gram0_right_eq box30498_13_gram1_checked box30498_13_gram2_checked

def box30498_13 : CoherenceTree 12 := .box box30498_13_gram0

theorem box30498_13_checked : box30498_13.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30498_13_gram0)
    box30498_13_start_eq box30498_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
