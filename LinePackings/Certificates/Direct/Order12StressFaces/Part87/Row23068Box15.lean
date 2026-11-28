module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram165
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram172
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.box23068_15_gram226

/-! # Gram checks for row 23068 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_15_gram9 : Tree 12 := .split 0 0x0 0 5 (177467398935328) box23068_15_gram10 box23068_15_gram15
private theorem box23068_15_gram9_checked : box23068_15_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram9_run box23068_15_gram9_left_eq box23068_15_gram9_right_eq box23068_15_gram10_checked box23068_15_gram15_checked

def box23068_15_gram5 : Tree 12 := .split 37 0x439040517132703254b1b460605240516570213032107094703254b1b460746021303210763270324051213032106352615254b1b9416570b460213032107032b0513250715021505310 1 11 (43591318686679) box23068_15_gram6 box23068_15_gram9
private theorem box23068_15_gram5_checked : box23068_15_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram5_run box23068_15_gram5_left_eq box23068_15_gram5_right_eq box23068_15_gram6_checked box23068_15_gram9_checked

def box23068_15_gram26 : Tree 12 := .split 10 0x763263b954b191b0b960b460b940b31061b5b051 0 5 (198955038078068) box23068_15_gram27 box23068_15_gram34
private theorem box23068_15_gram26_checked : box23068_15_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram26_run box23068_15_gram26_left_eq box23068_15_gram26_right_eq box23068_15_gram27_checked box23068_15_gram34_checked

def box23068_15_gram22 : Tree 12 := .split 3 0xb460b0512150 1 11 (43591318686679) box23068_15_gram23 box23068_15_gram26
private theorem box23068_15_gram22_checked : box23068_15_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram22_run box23068_15_gram22_left_eq box23068_15_gram22_right_eq box23068_15_gram23_checked box23068_15_gram26_checked

def box23068_15_gram4 : Tree 12 := .split 0 0x0 0 5 (188211218506698) box23068_15_gram5 box23068_15_gram22
private theorem box23068_15_gram4_checked : box23068_15_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram4_run box23068_15_gram4_left_eq box23068_15_gram4_right_eq box23068_15_gram5_checked box23068_15_gram22_checked

def box23068_15_gram39 : Tree 12 := .split 1 0x61b5 0 5 (177467398935328) box23068_15_gram40 box23068_15_gram49
private theorem box23068_15_gram39_checked : box23068_15_gram39.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram39_run box23068_15_gram39_left_eq box23068_15_gram39_right_eq box23068_15_gram40_checked box23068_15_gram49_checked

def box23068_15_gram72 : Tree 12 := .split 3 0x61b5605265b0 1 11 (77878685519373) box23068_15_gram73 box23068_15_gram80
private theorem box23068_15_gram72_checked : box23068_15_gram72.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram72_run box23068_15_gram72_left_eq box23068_15_gram72_right_eq box23068_15_gram73_checked box23068_15_gram80_checked

def box23068_15_gram60 : Tree 12 := .split 4 0x805185b1b781b051 0 5 (177467398935328) box23068_15_gram61 box23068_15_gram72
private theorem box23068_15_gram60_checked : box23068_15_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram60_run box23068_15_gram60_left_eq box23068_15_gram60_right_eq box23068_15_gram61_checked box23068_15_gram72_checked

def box23068_15_gram38 : Tree 12 := .split 1 0x8051 1 11 (71021212152834) box23068_15_gram39 box23068_15_gram60
private theorem box23068_15_gram38_checked : box23068_15_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram38_run box23068_15_gram38_left_eq box23068_15_gram38_right_eq box23068_15_gram39_checked box23068_15_gram60_checked

def box23068_15_gram93 : Tree 12 := .split 4 0x54b1b460b0515310 1 11 (64163738786295) box23068_15_gram94 box23068_15_gram97
private theorem box23068_15_gram93_checked : box23068_15_gram93.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram93_run box23068_15_gram93_left_eq box23068_15_gram93_right_eq box23068_15_gram94_checked box23068_15_gram97_checked

def box23068_15_gram92 : Tree 12 := .split 0 0x0 0 5 (198955038078068) box23068_15_gram93 box23068_15_gram104
private theorem box23068_15_gram92_checked : box23068_15_gram92.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram92_run box23068_15_gram92_left_eq box23068_15_gram92_right_eq box23068_15_gram93_checked box23068_15_gram104_checked

def box23068_15_gram120 : Tree 12 := .split 10 0x9541605254b165b043b091b0b960b460b310b051 0 5 (193583128292383) box23068_15_gram121 box23068_15_gram128
private theorem box23068_15_gram120_checked : box23068_15_gram120.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram120_run box23068_15_gram120_left_eq box23068_15_gram120_right_eq box23068_15_gram121_checked box23068_15_gram128_checked

def box23068_15_gram112 : Tree 12 := .split 1 0xb781 1 11 (77878685519373) box23068_15_gram113 box23068_15_gram120
private theorem box23068_15_gram112_checked : box23068_15_gram112.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram112_run box23068_15_gram112_left_eq box23068_15_gram112_right_eq box23068_15_gram113_checked box23068_15_gram120_checked

def box23068_15_gram133 : Tree 12 := .split 1 0x5310 1 11 (77878685519373) box23068_15_gram134 box23068_15_gram139
private theorem box23068_15_gram133_checked : box23068_15_gram133.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram111_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram133_run box23068_15_gram133_left_eq box23068_15_gram133_right_eq box23068_15_gram134_checked box23068_15_gram139_checked

def box23068_15_gram111 : Tree 12 := .split 2 0x805185b1 0 5 (198955038078068) box23068_15_gram112 box23068_15_gram133
private theorem box23068_15_gram111_checked : box23068_15_gram111.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram111_run box23068_15_gram111_left_eq box23068_15_gram111_right_eq box23068_15_gram112_checked box23068_15_gram133_checked

def box23068_15_gram91 : Tree 12 := .split 2 0x61b57150 1 11 (71021212152834) box23068_15_gram92 box23068_15_gram111
private theorem box23068_15_gram91_checked : box23068_15_gram91.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram91_run box23068_15_gram91_left_eq box23068_15_gram91_right_eq box23068_15_gram92_checked box23068_15_gram111_checked

def box23068_15_gram37 : Tree 12 := .split 2 0x85b1ba81 0 5 (188211218506698) box23068_15_gram38 box23068_15_gram91
private theorem box23068_15_gram37_checked : box23068_15_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram37_run box23068_15_gram37_left_eq box23068_15_gram37_right_eq box23068_15_gram38_checked box23068_15_gram91_checked

def box23068_15_gram3 : Tree 12 := .split 0 0x0 1 11 (57306265419757) box23068_15_gram4 box23068_15_gram37
private theorem box23068_15_gram3_checked : box23068_15_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram3_run box23068_15_gram3_left_eq box23068_15_gram3_right_eq box23068_15_gram4_checked box23068_15_gram37_checked

def box23068_15_gram1 : Tree 12 := .split 14 0x50212130712032102153703221303210215321303210215321303210 0 5 (166723579363958) box23068_15_gram2 box23068_15_gram3
private theorem box23068_15_gram1_checked : box23068_15_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram1_run box23068_15_gram1_left_eq box23068_15_gram1_right_eq box23068_15_gram2_checked box23068_15_gram3_checked

def box23068_15_gram157 : Tree 12 := .split 5 0x75327032321021505310 1 11 (91336283784558) box23068_15_gram158 box23068_15_gram165
private theorem box23068_15_gram157_checked : box23068_15_gram157.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram149_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram157_run box23068_15_gram157_left_eq box23068_15_gram157_right_eq box23068_15_gram158_checked box23068_15_gram165_checked

def box23068_15_gram149 : Tree 12 := .split 6 0x6510b7968051b96061b585b1 0 5 (177467398935328) box23068_15_gram150 box23068_15_gram157
private theorem box23068_15_gram149_checked : box23068_15_gram149.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram149_run box23068_15_gram149_left_eq box23068_15_gram149_right_eq box23068_15_gram150_checked box23068_15_gram157_checked

def box23068_15_gram148 : Tree 12 := .split 9 0x605265106052651061b5605265b061b0b051 1 11 (97936408683205) box23068_15_gram149 box23068_15_gram172
private theorem box23068_15_gram148_checked : box23068_15_gram148.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram148_run box23068_15_gram148_left_eq box23068_15_gram148_right_eq box23068_15_gram149_checked box23068_15_gram172_checked

def box23068_15_gram186 : Tree 12 := .split 0 0x0 0 5 (193583128292383) box23068_15_gram187 box23068_15_gram194
private theorem box23068_15_gram186_checked : box23068_15_gram186.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram185_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram186_run box23068_15_gram186_left_eq box23068_15_gram186_right_eq box23068_15_gram187_checked box23068_15_gram194_checked

def box23068_15_gram185 : Tree 12 := .split 8 0x6052651061b5605265b061b0b0518051 1 11 (91336283784558) box23068_15_gram186 box23068_15_gram199
private theorem box23068_15_gram185_checked : box23068_15_gram185.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram184_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram185_run box23068_15_gram185_left_eq box23068_15_gram185_right_eq box23068_15_gram186_checked box23068_15_gram199_checked

def box23068_15_gram184 : Tree 12 := .split 1 0x85b1 0 5 (198955038078068) box23068_15_gram185 box23068_15_gram204
private theorem box23068_15_gram184_checked : box23068_15_gram184.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram184_run box23068_15_gram184_left_eq box23068_15_gram184_right_eq box23068_15_gram185_checked box23068_15_gram204_checked

def box23068_15_gram183 : Tree 12 := .split 2 0xb7817150 1 11 (97936408683205) box23068_15_gram184 box23068_15_gram211
private theorem box23068_15_gram183_checked : box23068_15_gram183.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram147_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram183_run box23068_15_gram183_left_eq box23068_15_gram183_right_eq box23068_15_gram184_checked box23068_15_gram211_checked

def box23068_15_gram147 : Tree 12 := .split 0 0x0 0 5 (188211218506698) box23068_15_gram148 box23068_15_gram183
private theorem box23068_15_gram147_checked : box23068_15_gram147.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram146_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram147_run box23068_15_gram147_left_eq box23068_15_gram147_right_eq box23068_15_gram148_checked box23068_15_gram183_checked

def box23068_15_gram146 : Tree 12 := .split 0 0x0 1 11 (111136658480499) box23068_15_gram147 box23068_15_gram226
private theorem box23068_15_gram146_checked : box23068_15_gram146.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram144_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram146_run box23068_15_gram146_left_eq box23068_15_gram146_right_eq box23068_15_gram147_checked box23068_15_gram226_checked

def box23068_15_gram144 : Tree 12 := .split 14 0x50212130321021532130712032102153213032102153703221303210 0 5 (166723579363958) box23068_15_gram145 box23068_15_gram146
private theorem box23068_15_gram144_checked : box23068_15_gram144.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram144_run box23068_15_gram144_left_eq box23068_15_gram144_right_eq box23068_15_gram145_checked box23068_15_gram146_checked

def box23068_15_gram0 : Tree 12 := .split 6 0xa2738273ba81a581b4814390 1 11 (84736158885912) box23068_15_gram1 box23068_15_gram144
private theorem box23068_15_gram0_checked : box23068_15_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_start = true :=
  Tree.checkToFrom_split_eq box23068_15_gram0_run box23068_15_gram0_left_eq box23068_15_gram0_right_eq box23068_15_gram1_checked box23068_15_gram144_checked

def box23068_15 : CoherenceTree 12 := .box box23068_15_gram0

theorem box23068_15_checked : box23068_15.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23068_15_gram0)
    box23068_15_start_eq box23068_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
