module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.box30328_3_gram246

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_3_gram1 : Tree 12 := .split 3 0xa052b0512150 0 7 (109871822293413) box30328_3_gram2 box30328_3_gram37
private theorem box30328_3_gram1_checked : box30328_3_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram1_run box30328_3_gram1_left_eq box30328_3_gram1_right_eq box30328_3_gram2_checked box30328_3_gram37_checked

def box30328_3_gram78 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (133535555458154) box30328_3_gram79 box30328_3_gram88
private theorem box30328_3_gram78_checked : box30328_3_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram78_run box30328_3_gram78_left_eq box30328_3_gram78_right_eq box30328_3_gram79_checked box30328_3_gram88_checked

def box30328_3_gram77 : Tree 12 := .split 0 0x0 5 7 (-158661617238822) box30328_3_gram78 box30328_3_gram97
private theorem box30328_3_gram77_checked : box30328_3_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram77_run box30328_3_gram77_left_eq box30328_3_gram77_right_eq box30328_3_gram78_checked box30328_3_gram97_checked

def box30328_3_gram71 : Tree 12 := .split 1 0x2150 0 7 (62544355963930) box30328_3_gram72 box30328_3_gram77
private theorem box30328_3_gram71_checked : box30328_3_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram71_run box30328_3_gram71_left_eq box30328_3_gram71_right_eq box30328_3_gram72_checked box30328_3_gram77_checked

def box30328_3_gram150 : Tree 12 := .split 0 0x0 0 5 (180863021787637) box30328_3_gram151 box30328_3_gram162
private theorem box30328_3_gram150_checked : box30328_3_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram150_run box30328_3_gram150_left_eq box30328_3_gram150_right_eq box30328_3_gram151_checked box30328_3_gram162_checked

def box30328_3_gram132 : Tree 12 := .split 1 0xa073 5 7 (-158661617238822) box30328_3_gram133 box30328_3_gram150
private theorem box30328_3_gram132_checked : box30328_3_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram132_run box30328_3_gram132_left_eq box30328_3_gram132_right_eq box30328_3_gram133_checked box30328_3_gram150_checked

def box30328_3_gram112 : Tree 12 := .split 2 0xa0522150 0 7 (62544355963930) box30328_3_gram113 box30328_3_gram132
private theorem box30328_3_gram112_checked : box30328_3_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram70_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram112_run box30328_3_gram112_left_eq box30328_3_gram112_right_eq box30328_3_gram113_checked box30328_3_gram132_checked

def box30328_3_gram70 : Tree 12 := .split 0 0x0 0 5 (157199288622896) box30328_3_gram71 box30328_3_gram112
private theorem box30328_3_gram70_checked : box30328_3_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram69_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram70_run box30328_3_gram70_left_eq box30328_3_gram70_right_eq box30328_3_gram71_checked box30328_3_gram112_checked

def box30328_3_gram69 : Tree 12 := .split 0 0x0 5 7 (-112796479525265) box30328_3_gram70 box30328_3_gram177
private theorem box30328_3_gram69_checked : box30328_3_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram68_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram69_run box30328_3_gram69_left_eq box30328_3_gram69_right_eq box30328_3_gram70_checked box30328_3_gram177_checked

def box30328_3_gram193 : Tree 12 := .split 1 0x8073 5 7 (-158661617238822) box30328_3_gram194 box30328_3_gram207
private theorem box30328_3_gram193_checked : box30328_3_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram193_run box30328_3_gram193_left_eq box30328_3_gram193_right_eq box30328_3_gram194_checked box30328_3_gram207_checked

def box30328_3_gram192 : Tree 12 := .split 0 0x0 0 7 (157199288622896) box30328_3_gram193 box30328_3_gram228
private theorem box30328_3_gram192_checked : box30328_3_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram191_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram192_run box30328_3_gram192_left_eq box30328_3_gram192_right_eq box30328_3_gram193_checked box30328_3_gram228_checked

def box30328_3_gram191 : Tree 12 := .split 1 0x72a5 0 5 (157199288622896) box30328_3_gram192 box30328_3_gram229
private theorem box30328_3_gram191_checked : box30328_3_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram190_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram191_run box30328_3_gram191_left_eq box30328_3_gram191_right_eq box30328_3_gram192_checked box30328_3_gram229_checked

def box30328_3_gram190 : Tree 12 := .split 2 0xa0737230 5 7 (-112796479525265) box30328_3_gram191 box30328_3_gram246
private theorem box30328_3_gram190_checked : box30328_3_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram190_run box30328_3_gram190_left_eq box30328_3_gram190_right_eq box30328_3_gram191_checked box30328_3_gram246_checked

def box30328_3_gram68 : Tree 12 := .split 1 0x4051 0 7 (109871822293413) box30328_3_gram69 box30328_3_gram190
private theorem box30328_3_gram68_checked : box30328_3_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram68_run box30328_3_gram68_left_eq box30328_3_gram68_right_eq box30328_3_gram69_checked box30328_3_gram190_checked

def box30328_3_gram0 : Tree 12 := .split 1 0x6320 0 5 (109871822293413) box30328_3_gram1 box30328_3_gram68
private theorem box30328_3_gram0_checked : box30328_3_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_start = true :=
  Tree.checkToFrom_split_eq box30328_3_gram0_run box30328_3_gram0_left_eq box30328_3_gram0_right_eq box30328_3_gram1_checked box30328_3_gram68_checked

def box30328_3 : CoherenceTree 12 := .box box30328_3_gram0

theorem box30328_3_checked : box30328_3.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (204342036998912, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (204342036998912, 204526754952379)) (t := box30328_3_gram0)
    box30328_3_start_eq box30328_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
