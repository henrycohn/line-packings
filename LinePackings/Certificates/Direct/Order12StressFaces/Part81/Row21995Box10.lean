module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram230
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.box21995_10_gram258

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_10_gram4 : Tree 12 := .split 2 0x70327385 1 11 (47045584883690) box21995_10_gram5 box21995_10_gram12
private theorem box21995_10_gram4_checked : box21995_10_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram4_run box21995_10_gram4_left_eq box21995_10_gram4_right_eq box21995_10_gram5_checked box21995_10_gram12_checked

def box21995_10_gram2 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box21995_10_gram3 box21995_10_gram4
private theorem box21995_10_gram2_checked : box21995_10_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram2_run box21995_10_gram2_left_eq box21995_10_gram2_right_eq box21995_10_gram3_checked box21995_10_gram4_checked

def box21995_10_gram37 : Tree 12 := .split 5 0x73857032325021505310 1 11 (81005383912851) box21995_10_gram38 box21995_10_gram47
private theorem box21995_10_gram37_checked : box21995_10_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram37_run box21995_10_gram37_left_eq box21995_10_gram37_right_eq box21995_10_gram38_checked box21995_10_gram47_checked

def box21995_10_gram60 : Tree 12 := .split 0 0x0 1 11 (81005383912851) box21995_10_gram61 box21995_10_gram72
private theorem box21995_10_gram60_checked : box21995_10_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram60_run box21995_10_gram60_left_eq box21995_10_gram60_right_eq box21995_10_gram61_checked box21995_10_gram72_checked

def box21995_10_gram36 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box21995_10_gram37 box21995_10_gram60
private theorem box21995_10_gram36_checked : box21995_10_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram36_run box21995_10_gram36_left_eq box21995_10_gram36_right_eq box21995_10_gram37_checked box21995_10_gram60_checked

def box21995_10_gram89 : Tree 12 := .split 0 0x0 0 5 (175620698837816) box21995_10_gram90 box21995_10_gram97
private theorem box21995_10_gram89_checked : box21995_10_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram88_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram89_run box21995_10_gram89_left_eq box21995_10_gram89_right_eq box21995_10_gram90_checked box21995_10_gram97_checked

def box21995_10_gram110 : Tree 12 := .split 0 0x0 0 5 (175620698837816) box21995_10_gram111 box21995_10_gram118
private theorem box21995_10_gram110_checked : box21995_10_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram88_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram110_run box21995_10_gram110_left_eq box21995_10_gram110_right_eq box21995_10_gram111_checked box21995_10_gram118_checked

def box21995_10_gram88 : Tree 12 := .split 1 0x7032 1 11 (103645249932291) box21995_10_gram89 box21995_10_gram110
private theorem box21995_10_gram88_checked : box21995_10_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram88_run box21995_10_gram88_left_eq box21995_10_gram88_right_eq box21995_10_gram89_checked box21995_10_gram110_checked

def box21995_10_gram132 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram133 box21995_10_gram148
private theorem box21995_10_gram132_checked : box21995_10_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram131_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram132_run box21995_10_gram132_left_eq box21995_10_gram132_right_eq box21995_10_gram133_checked box21995_10_gram148_checked

def box21995_10_gram157 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram158 box21995_10_gram173
private theorem box21995_10_gram157_checked : box21995_10_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram131_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram157_run box21995_10_gram157_left_eq box21995_10_gram157_right_eq box21995_10_gram158_checked box21995_10_gram173_checked

def box21995_10_gram131 : Tree 12 := .split 0 0x0 1 11 (103645249932291) box21995_10_gram132 box21995_10_gram157
private theorem box21995_10_gram131_checked : box21995_10_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram87_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram131_run box21995_10_gram131_left_eq box21995_10_gram131_right_eq box21995_10_gram132_checked box21995_10_gram157_checked

def box21995_10_gram87 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box21995_10_gram88 box21995_10_gram131
private theorem box21995_10_gram87_checked : box21995_10_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram87_run box21995_10_gram87_left_eq box21995_10_gram87_right_eq box21995_10_gram88_checked box21995_10_gram131_checked

def box21995_10_gram35 : Tree 12 := .split 0 0x0 1 11 (92325316922571) box21995_10_gram36 box21995_10_gram87
private theorem box21995_10_gram35_checked : box21995_10_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram35_run box21995_10_gram35_left_eq box21995_10_gram35_right_eq box21995_10_gram36_checked box21995_10_gram87_checked

def box21995_10_gram33 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box21995_10_gram34 box21995_10_gram35
private theorem box21995_10_gram33_checked : box21995_10_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram33_run box21995_10_gram33_left_eq box21995_10_gram33_right_eq box21995_10_gram34_checked box21995_10_gram35_checked

def box21995_10_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215332102153 1 11 (69685450903131) box21995_10_gram2 box21995_10_gram33
private theorem box21995_10_gram1_checked : box21995_10_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram1_run box21995_10_gram1_left_eq box21995_10_gram1_right_eq box21995_10_gram2_checked box21995_10_gram33_checked

def box21995_10_gram212 : Tree 12 := .split 0 0x0 1 11 (126285115951732) box21995_10_gram213 box21995_10_gram230
private theorem box21995_10_gram212_checked : box21995_10_gram212.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram190_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram212_run box21995_10_gram212_left_eq box21995_10_gram212_right_eq box21995_10_gram213_checked box21995_10_gram230_checked

def box21995_10_gram190 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box21995_10_gram191 box21995_10_gram212
private theorem box21995_10_gram190_checked : box21995_10_gram190.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram189_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram190_run box21995_10_gram190_left_eq box21995_10_gram190_right_eq box21995_10_gram191_checked box21995_10_gram212_checked

def box21995_10_gram189 : Tree 12 := .split 0 0x0 1 11 (137605048961452) box21995_10_gram190 box21995_10_gram243
private theorem box21995_10_gram189_checked : box21995_10_gram189.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram187_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram189_run box21995_10_gram189_left_eq box21995_10_gram189_right_eq box21995_10_gram190_checked box21995_10_gram243_checked

def box21995_10_gram187 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box21995_10_gram188 box21995_10_gram189
private theorem box21995_10_gram187_checked : box21995_10_gram187.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram186_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram187_run box21995_10_gram187_left_eq box21995_10_gram187_right_eq box21995_10_gram188_checked box21995_10_gram189_checked

def box21995_10_gram186 : Tree 12 := .split 13 0x50212130321021532130321021532130321021533210215398b1 1 11 (160244914980893) box21995_10_gram187 box21995_10_gram258
private theorem box21995_10_gram186_checked : box21995_10_gram186.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram186_run box21995_10_gram186_left_eq box21995_10_gram186_right_eq box21995_10_gram187_checked box21995_10_gram258_checked

def box21995_10_gram0 : Tree 12 := .split 8 0x80515021213032107185215321303210 1 11 (114965182942012) box21995_10_gram1 box21995_10_gram186
private theorem box21995_10_gram0_checked : box21995_10_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_start = true :=
  Tree.checkToFrom_split_eq box21995_10_gram0_run box21995_10_gram0_left_eq box21995_10_gram0_right_eq box21995_10_gram1_checked box21995_10_gram186_checked

def box21995_10 : CoherenceTree 12 := .box box21995_10_gram0

theorem box21995_10_checked : box21995_10.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21995_10_gram0)
    box21995_10_start_eq box21995_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
