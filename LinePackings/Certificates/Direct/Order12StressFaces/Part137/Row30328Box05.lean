module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram230
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram250
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.box30328_5_gram268

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_5_gram1 : Tree 12 := .split 2 0xa052b051 0 7 (110593422978630) box30328_5_gram2 box30328_5_gram37
private theorem box30328_5_gram1_checked : box30328_5_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram1_run box30328_5_gram1_left_eq box30328_5_gram1_right_eq box30328_5_gram2_checked box30328_5_gram37_checked

def box30328_5_gram85 : Tree 12 := .split 0 0x0 5 7 (-159401667357086) box30328_5_gram86 box30328_5_gram107
private theorem box30328_5_gram85_checked : box30328_5_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram85_run box30328_5_gram85_left_eq box30328_5_gram85_right_eq box30328_5_gram86_checked box30328_5_gram107_checked

def box30328_5_gram79 : Tree 12 := .split 1 0x2150 0 7 (63442039038289) box30328_5_gram80 box30328_5_gram85
private theorem box30328_5_gram79_checked : box30328_5_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram79_run box30328_5_gram79_left_eq box30328_5_gram79_right_eq box30328_5_gram80_checked box30328_5_gram85_checked

def box30328_5_gram168 : Tree 12 := .split 0 0x0 0 5 (181320498889141) box30328_5_gram169 box30328_5_gram180
private theorem box30328_5_gram168_checked : box30328_5_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram168_run box30328_5_gram168_left_eq box30328_5_gram168_right_eq box30328_5_gram169_checked box30328_5_gram180_checked

def box30328_5_gram148 : Tree 12 := .split 1 0xa073 5 7 (-159401667357086) box30328_5_gram149 box30328_5_gram168
private theorem box30328_5_gram148_checked : box30328_5_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram126_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram148_run box30328_5_gram148_left_eq box30328_5_gram148_right_eq box30328_5_gram149_checked box30328_5_gram168_checked

def box30328_5_gram126 : Tree 12 := .split 1 0xa052 0 7 (63442039038289) box30328_5_gram127 box30328_5_gram148
private theorem box30328_5_gram126_checked : box30328_5_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram126_run box30328_5_gram126_left_eq box30328_5_gram126_right_eq box30328_5_gram127_checked box30328_5_gram148_checked

def box30328_5_gram78 : Tree 12 := .split 0 0x0 0 5 (157744806918971) box30328_5_gram79 box30328_5_gram126
private theorem box30328_5_gram78_checked : box30328_5_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram78_run box30328_5_gram78_left_eq box30328_5_gram78_right_eq box30328_5_gram79_checked box30328_5_gram126_checked

def box30328_5_gram77 : Tree 12 := .split 0 0x0 5 7 (-113907143854859) box30328_5_gram78 box30328_5_gram195
private theorem box30328_5_gram77_checked : box30328_5_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram77_run box30328_5_gram77_left_eq box30328_5_gram77_right_eq box30328_5_gram78_checked box30328_5_gram195_checked

def box30328_5_gram229 : Tree 12 := .split 1 0xba75 0 5 (134169114948800) box30328_5_gram230 box30328_5_gram239
private theorem box30328_5_gram229_checked : box30328_5_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram229_run box30328_5_gram229_left_eq box30328_5_gram229_right_eq box30328_5_gram230_checked box30328_5_gram239_checked

def box30328_5_gram213 : Tree 12 := .split 1 0x8073 5 7 (-159401667357086) box30328_5_gram214 box30328_5_gram229
private theorem box30328_5_gram213_checked : box30328_5_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram213_run box30328_5_gram213_left_eq box30328_5_gram213_right_eq box30328_5_gram214_checked box30328_5_gram229_checked

def box30328_5_gram212 : Tree 12 := .split 0 0x0 0 7 (157744806918971) box30328_5_gram213 box30328_5_gram250
private theorem box30328_5_gram212_checked : box30328_5_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram212_run box30328_5_gram212_left_eq box30328_5_gram212_right_eq box30328_5_gram213_checked box30328_5_gram250_checked

def box30328_5_gram211 : Tree 12 := .split 1 0x72a5 0 5 (157744806918971) box30328_5_gram212 box30328_5_gram251
private theorem box30328_5_gram211_checked : box30328_5_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram210_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram211_run box30328_5_gram211_left_eq box30328_5_gram211_right_eq box30328_5_gram212_checked box30328_5_gram251_checked

def box30328_5_gram210 : Tree 12 := .split 2 0xa0737230 5 7 (-113907143854859) box30328_5_gram211 box30328_5_gram268
private theorem box30328_5_gram210_checked : box30328_5_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram210_run box30328_5_gram210_left_eq box30328_5_gram210_right_eq box30328_5_gram211_checked box30328_5_gram268_checked

def box30328_5_gram76 : Tree 12 := .split 0 0x0 0 7 (110593422978630) box30328_5_gram77 box30328_5_gram210
private theorem box30328_5_gram76_checked : box30328_5_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram76_run box30328_5_gram76_left_eq box30328_5_gram76_right_eq box30328_5_gram77_checked box30328_5_gram210_checked

def box30328_5_gram0 : Tree 12 := .split 1 0x6320 0 5 (110593422978630) box30328_5_gram1 box30328_5_gram76
private theorem box30328_5_gram0_checked : box30328_5_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_start = true :=
  Tree.checkToFrom_split_eq box30328_5_gram0_run box30328_5_gram0_left_eq box30328_5_gram0_right_eq box30328_5_gram1_checked box30328_5_gram76_checked

def box30328_5 : CoherenceTree 12 := .box box30328_5_gram0

theorem box30328_5_checked : box30328_5.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (204711472905845, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (204711472905845, 204896190859312)) (t := box30328_5_gram0)
    box30328_5_start_eq box30328_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
