module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram182
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.box30328_0_gram230

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_0_gram1 : Tree 12 := .split 4 0x3120a052b0512150 0 7 (108791239582945) box30328_0_gram2 box30328_0_gram31
private theorem box30328_0_gram1_checked : box30328_0_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram1_run box30328_0_gram1_left_eq box30328_0_gram1_right_eq box30328_0_gram2_checked box30328_0_gram31_checked

def box30328_0_gram87 : Tree 12 := .split 0 0x0 5 7 (-157600471973857) box30328_0_gram88 box30328_0_gram101
private theorem box30328_0_gram87_checked : box30328_0_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram87_run box30328_0_gram87_left_eq box30328_0_gram87_right_eq box30328_0_gram88_checked box30328_0_gram101_checked

def box30328_0_gram81 : Tree 12 := .split 1 0x2150 0 7 (61200558828427) box30328_0_gram82 box30328_0_gram87
private theorem box30328_0_gram81_checked : box30328_0_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram81_run box30328_0_gram81_left_eq box30328_0_gram81_right_eq box30328_0_gram82_checked box30328_0_gram87_checked

def box30328_0_gram132 : Tree 12 := .split 1 0xa073 5 7 (-157600471973857) box30328_0_gram133 box30328_0_gram146
private theorem box30328_0_gram132_checked : box30328_0_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram132_run box30328_0_gram132_left_eq box30328_0_gram132_right_eq box30328_0_gram133_checked box30328_0_gram146_checked

def box30328_0_gram116 : Tree 12 := .split 0 0x0 0 7 (61200558828427) box30328_0_gram117 box30328_0_gram132
private theorem box30328_0_gram116_checked : box30328_0_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram116_run box30328_0_gram116_left_eq box30328_0_gram116_right_eq box30328_0_gram117_checked box30328_0_gram132_checked

def box30328_0_gram80 : Tree 12 := .split 0 0x0 0 5 (156381920337462) box30328_0_gram81 box30328_0_gram116
private theorem box30328_0_gram80_checked : box30328_0_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram80_run box30328_0_gram80_left_eq box30328_0_gram80_right_eq box30328_0_gram81_checked box30328_0_gram116_checked

def box30328_0_gram79 : Tree 12 := .split 0 0x0 5 7 (-111228342855733) box30328_0_gram80 box30328_0_gram169
private theorem box30328_0_gram79_checked : box30328_0_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram79_run box30328_0_gram79_left_eq box30328_0_gram79_right_eq box30328_0_gram80_checked box30328_0_gram169_checked

def box30328_0_gram181 : Tree 12 := .split 1 0x8073 5 7 (-157600471973857) box30328_0_gram182 box30328_0_gram195
private theorem box30328_0_gram181_checked : box30328_0_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram181_run box30328_0_gram181_left_eq box30328_0_gram181_right_eq box30328_0_gram182_checked box30328_0_gram195_checked

def box30328_0_gram180 : Tree 12 := .split 0 0x0 0 7 (156381920337462) box30328_0_gram181 box30328_0_gram208
private theorem box30328_0_gram180_checked : box30328_0_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram180_run box30328_0_gram180_left_eq box30328_0_gram180_right_eq box30328_0_gram181_checked box30328_0_gram208_checked

def box30328_0_gram179 : Tree 12 := .split 0 0x0 0 5 (156381920337462) box30328_0_gram180 box30328_0_gram213
private theorem box30328_0_gram179_checked : box30328_0_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram178_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram179_run box30328_0_gram179_left_eq box30328_0_gram179_right_eq box30328_0_gram180_checked box30328_0_gram213_checked

def box30328_0_gram178 : Tree 12 := .split 2 0xa0737230 5 7 (-111228342855733) box30328_0_gram179 box30328_0_gram230
private theorem box30328_0_gram178_checked : box30328_0_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram178_run box30328_0_gram178_left_eq box30328_0_gram178_right_eq box30328_0_gram179_checked box30328_0_gram230_checked

def box30328_0_gram78 : Tree 12 := .split 1 0x4051 0 7 (108791239582945) box30328_0_gram79 box30328_0_gram178
private theorem box30328_0_gram78_checked : box30328_0_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram78_run box30328_0_gram78_left_eq box30328_0_gram78_right_eq box30328_0_gram79_checked box30328_0_gram178_checked

def box30328_0_gram0 : Tree 12 := .split 1 0x6320 0 5 (108791239582945) box30328_0_gram1 box30328_0_gram78
private theorem box30328_0_gram0_checked : box30328_0_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_start = true :=
  Tree.checkToFrom_split_eq box30328_0_gram0_run box30328_0_gram0_left_eq box30328_0_gram0_right_eq box30328_0_gram1_checked box30328_0_gram78_checked

def box30328_0 : CoherenceTree 12 := .box box30328_0_gram0

theorem box30328_0_checked : box30328_0.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (203787883138514, 203972601091980) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 203972601091980)) (t := box30328_0_gram0)
    box30328_0_start_eq box30328_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
