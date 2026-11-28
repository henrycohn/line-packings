module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram186
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram231
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.box21995_11_gram294

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_11_gram12 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box21995_11_gram13 box21995_11_gram24
private theorem box21995_11_gram12_checked : box21995_11_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram12_run box21995_11_gram12_left_eq box21995_11_gram12_right_eq box21995_11_gram13_checked box21995_11_gram24_checked

def box21995_11_gram4 : Tree 12 := .split 2 0x70327385 1 11 (47885108687234) box21995_11_gram5 box21995_11_gram12
private theorem box21995_11_gram4_checked : box21995_11_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram4_run box21995_11_gram4_left_eq box21995_11_gram4_right_eq box21995_11_gram5_checked box21995_11_gram12_checked

def box21995_11_gram2 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box21995_11_gram3 box21995_11_gram4
private theorem box21995_11_gram2_checked : box21995_11_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram2_run box21995_11_gram2_left_eq box21995_11_gram2_right_eq box21995_11_gram3_checked box21995_11_gram4_checked

def box21995_11_gram55 : Tree 12 := .split 0 0x0 0 5 (175995856655868) box21995_11_gram56 box21995_11_gram63
private theorem box21995_11_gram55_checked : box21995_11_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram55_run box21995_11_gram55_left_eq box21995_11_gram55_right_eq box21995_11_gram56_checked box21995_11_gram63_checked

def box21995_11_gram39 : Tree 12 := .split 3 0x703232505310 1 11 (81468816110439) box21995_11_gram40 box21995_11_gram55
private theorem box21995_11_gram39_checked : box21995_11_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram39_run box21995_11_gram39_left_eq box21995_11_gram39_right_eq box21995_11_gram40_checked box21995_11_gram55_checked

def box21995_11_gram72 : Tree 12 := .split 0 0x0 1 11 (81468816110439) box21995_11_gram73 box21995_11_gram84
private theorem box21995_11_gram72_checked : box21995_11_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram72_run box21995_11_gram72_left_eq box21995_11_gram72_right_eq box21995_11_gram73_checked box21995_11_gram84_checked

def box21995_11_gram38 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box21995_11_gram39 box21995_11_gram72
private theorem box21995_11_gram38_checked : box21995_11_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram38_run box21995_11_gram38_left_eq box21995_11_gram38_right_eq box21995_11_gram39_checked box21995_11_gram72_checked

def box21995_11_gram103 : Tree 12 := .split 0 0x0 0 5 (175995856655868) box21995_11_gram104 box21995_11_gram111
private theorem box21995_11_gram103_checked : box21995_11_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram102_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram103_run box21995_11_gram103_left_eq box21995_11_gram103_right_eq box21995_11_gram104_checked box21995_11_gram111_checked

def box21995_11_gram134 : Tree 12 := .split 0 0x0 1 11 (109455238963109) box21995_11_gram135 box21995_11_gram142
private theorem box21995_11_gram134_checked : box21995_11_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram126_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram134_run box21995_11_gram134_left_eq box21995_11_gram134_right_eq box21995_11_gram135_checked box21995_11_gram142_checked

def box21995_11_gram126 : Tree 12 := .split 0 0x0 0 5 (175995856655868) box21995_11_gram127 box21995_11_gram134
private theorem box21995_11_gram126_checked : box21995_11_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram102_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram126_run box21995_11_gram126_left_eq box21995_11_gram126_right_eq box21995_11_gram127_checked box21995_11_gram134_checked

def box21995_11_gram102 : Tree 12 := .split 1 0x7032 1 11 (103857954392575) box21995_11_gram103 box21995_11_gram126
private theorem box21995_11_gram102_checked : box21995_11_gram102.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram101_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram102_run box21995_11_gram102_left_eq box21995_11_gram102_right_eq box21995_11_gram103_checked box21995_11_gram126_checked

def box21995_11_gram150 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram151 box21995_11_gram166
private theorem box21995_11_gram150_checked : box21995_11_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram149_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram150_run box21995_11_gram150_left_eq box21995_11_gram150_right_eq box21995_11_gram151_checked box21995_11_gram166_checked

def box21995_11_gram178 : Tree 12 := .split 0 0x0 1 11 (109455238963109) box21995_11_gram179 box21995_11_gram186
private theorem box21995_11_gram178_checked : box21995_11_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram177_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram178_run box21995_11_gram178_left_eq box21995_11_gram178_right_eq box21995_11_gram179_checked box21995_11_gram186_checked

def box21995_11_gram177 : Tree 12 := .split 1 0x98b1 0 5 (197479361566427) box21995_11_gram178 box21995_11_gram193
private theorem box21995_11_gram177_checked : box21995_11_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram149_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram177_run box21995_11_gram177_left_eq box21995_11_gram177_right_eq box21995_11_gram178_checked box21995_11_gram193_checked

def box21995_11_gram149 : Tree 12 := .split 0 0x0 1 11 (103857954392575) box21995_11_gram150 box21995_11_gram177
private theorem box21995_11_gram149_checked : box21995_11_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram101_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram149_run box21995_11_gram149_left_eq box21995_11_gram149_right_eq box21995_11_gram150_checked box21995_11_gram177_checked

def box21995_11_gram101 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box21995_11_gram102 box21995_11_gram149
private theorem box21995_11_gram101_checked : box21995_11_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram101_run box21995_11_gram101_left_eq box21995_11_gram101_right_eq box21995_11_gram102_checked box21995_11_gram149_checked

def box21995_11_gram37 : Tree 12 := .split 0 0x0 1 11 (92663385251507) box21995_11_gram38 box21995_11_gram101
private theorem box21995_11_gram37_checked : box21995_11_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram37_run box21995_11_gram37_left_eq box21995_11_gram37_right_eq box21995_11_gram38_checked box21995_11_gram101_checked

def box21995_11_gram35 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box21995_11_gram36 box21995_11_gram37
private theorem box21995_11_gram35_checked : box21995_11_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram35_run box21995_11_gram35_left_eq box21995_11_gram35_right_eq box21995_11_gram36_checked box21995_11_gram37_checked

def box21995_11_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215332102153 1 11 (70274246969371) box21995_11_gram2 box21995_11_gram35
private theorem box21995_11_gram1_checked : box21995_11_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram1_run box21995_11_gram1_left_eq box21995_11_gram1_right_eq box21995_11_gram2_checked box21995_11_gram35_checked

def box21995_11_gram213 : Tree 12 := .split 0 0x0 1 11 (126247092674712) box21995_11_gram214 box21995_11_gram231
private theorem box21995_11_gram213_checked : box21995_11_gram213.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram212_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram213_run box21995_11_gram213_left_eq box21995_11_gram213_right_eq box21995_11_gram214_checked box21995_11_gram231_checked

def box21995_11_gram242 : Tree 12 := .split 0 0x0 1 11 (126247092674712) box21995_11_gram243 box21995_11_gram264
private theorem box21995_11_gram242_checked : box21995_11_gram242.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram212_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram242_run box21995_11_gram242_left_eq box21995_11_gram242_right_eq box21995_11_gram243_checked box21995_11_gram264_checked

def box21995_11_gram212 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box21995_11_gram213 box21995_11_gram242
private theorem box21995_11_gram212_checked : box21995_11_gram212.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram211_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram212_run box21995_11_gram212_left_eq box21995_11_gram212_right_eq box21995_11_gram213_checked box21995_11_gram242_checked

def box21995_11_gram211 : Tree 12 := .split 0 0x0 1 11 (137441661815780) box21995_11_gram212 box21995_11_gram279
private theorem box21995_11_gram211_checked : box21995_11_gram211.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram209_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram211_run box21995_11_gram211_left_eq box21995_11_gram211_right_eq box21995_11_gram212_checked box21995_11_gram279_checked

def box21995_11_gram209 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box21995_11_gram210 box21995_11_gram211
private theorem box21995_11_gram209_checked : box21995_11_gram209.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram208_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram209_run box21995_11_gram209_left_eq box21995_11_gram209_right_eq box21995_11_gram210_checked box21995_11_gram211_checked

def box21995_11_gram208 : Tree 12 := .split 13 0x502121303210215321303210215321303210215398b121303210 1 11 (159830800097917) box21995_11_gram209 box21995_11_gram294
private theorem box21995_11_gram208_checked : box21995_11_gram208.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram208_run box21995_11_gram208_left_eq box21995_11_gram208_right_eq box21995_11_gram209_checked box21995_11_gram294_checked

def box21995_11_gram0 : Tree 12 := .split 9 0x805150212130321071852153325121303210 1 11 (115052523533644) box21995_11_gram1 box21995_11_gram208
private theorem box21995_11_gram0_checked : box21995_11_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_start = true :=
  Tree.checkToFrom_split_eq box21995_11_gram0_run box21995_11_gram0_left_eq box21995_11_gram0_right_eq box21995_11_gram1_checked box21995_11_gram208_checked

def box21995_11 : CoherenceTree 12 := .box box21995_11_gram0

theorem box21995_11_checked : box21995_11.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21995_11_gram0)
    box21995_11_start_eq box21995_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
