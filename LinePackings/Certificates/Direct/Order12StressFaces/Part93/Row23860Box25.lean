module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.box23860_25_gram160

/-! # Gram checks for row 23860 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_25_gram8 : Tree 12 := .split 14 0x70323240425360526510431061b54051432161b054b1b051b7203210 0 5 (177910075228103) box23860_25_gram9 box23860_25_gram16
private theorem box23860_25_gram8_checked : box23860_25_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram8_run box23860_25_gram8_left_eq box23860_25_gram8_right_eq box23860_25_gram9_checked box23860_25_gram16_checked

def box23860_25_gram25 : Tree 12 := .split 5 0x6052654161b061b5b051 0 5 (177910075228103) box23860_25_gram26 box23860_25_gram33
private theorem box23860_25_gram25_checked : box23860_25_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram25_run box23860_25_gram25_left_eq box23860_25_gram25_right_eq box23860_25_gram26_checked box23860_25_gram33_checked

def box23860_25_gram7 : Tree 12 := .split 7 0xb2512130321073854251b0512150 1 11 (81907382597528) box23860_25_gram8 box23860_25_gram25
private theorem box23860_25_gram7_checked : box23860_25_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram7_run box23860_25_gram7_left_eq box23860_25_gram7_right_eq box23860_25_gram8_checked box23860_25_gram25_checked

def box23860_25_gram45 : Tree 12 := .split 2 0xa5b454b1 0 5 (198363725028461) box23860_25_gram46 box23860_25_gram53
private theorem box23860_25_gram45_checked : box23860_25_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram44_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram45_run box23860_25_gram45_left_eq box23860_25_gram45_right_eq box23860_25_gram46_checked box23860_25_gram53_checked

def box23860_25_gram59 : Tree 12 := .split 12 0x6052a541654164b061b061b5a1434351b051405195305310 1 11 (87384622422173) box23860_25_gram60 box23860_25_gram65
private theorem box23860_25_gram59_checked : box23860_25_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram58_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram59_run box23860_25_gram59_left_eq box23860_25_gram59_right_eq box23860_25_gram60_checked box23860_25_gram65_checked

def box23860_25_gram58 : Tree 12 := .split 1 0x54b1 0 5 (198363725028461) box23860_25_gram59 box23860_25_gram70
private theorem box23860_25_gram58_checked : box23860_25_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram44_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram58_run box23860_25_gram58_left_eq box23860_25_gram58_right_eq box23860_25_gram59_checked box23860_25_gram70_checked

def box23860_25_gram44 : Tree 12 := .split 0 0x0 1 11 (81907382597528) box23860_25_gram45 box23860_25_gram58
private theorem box23860_25_gram44_checked : box23860_25_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram44_run box23860_25_gram44_left_eq box23860_25_gram44_right_eq box23860_25_gram45_checked box23860_25_gram58_checked

def box23860_25_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (188136900128282) box23860_25_gram7 box23860_25_gram44
private theorem box23860_25_gram6_checked : box23860_25_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram6_run box23860_25_gram6_left_eq box23860_25_gram6_right_eq box23860_25_gram7_checked box23860_25_gram44_checked

def box23860_25_gram81 : Tree 12 := .split 4 0x4310405161b554b1 0 5 (177910075228103) box23860_25_gram82 box23860_25_gram85
private theorem box23860_25_gram81_checked : box23860_25_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram80_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram81_run box23860_25_gram81_left_eq box23860_25_gram81_right_eq box23860_25_gram82_checked box23860_25_gram85_checked

def box23860_25_gram80 : Tree 12 := .split 6 0x651061b061b57385b0518051 1 11 (103816341896108) box23860_25_gram81 box23860_25_gram92
private theorem box23860_25_gram80_checked : box23860_25_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram79_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram80_run box23860_25_gram80_left_eq box23860_25_gram80_right_eq box23860_25_gram81_checked box23860_25_gram92_checked

def box23860_25_gram108 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (98339102071463) box23860_25_gram109 box23860_25_gram114
private theorem box23860_25_gram108_checked : box23860_25_gram108.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram98_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram108_run box23860_25_gram108_left_eq box23860_25_gram108_right_eq box23860_25_gram109_checked box23860_25_gram114_checked

def box23860_25_gram98 : Tree 12 := .split 2 0x61b554b1 0 5 (198363725028461) box23860_25_gram99 box23860_25_gram108
private theorem box23860_25_gram98_checked : box23860_25_gram98.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram97_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram98_run box23860_25_gram98_left_eq box23860_25_gram98_right_eq box23860_25_gram99_checked box23860_25_gram108_checked

def box23860_25_gram97 : Tree 12 := .split 0 0x0 1 11 (103816341896108) box23860_25_gram98 box23860_25_gram117
private theorem box23860_25_gram97_checked : box23860_25_gram97.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram79_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram97_run box23860_25_gram97_left_eq box23860_25_gram97_right_eq box23860_25_gram98_checked box23860_25_gram117_checked

def box23860_25_gram79 : Tree 12 := .split 1 0x4381 0 5 (188136900128282) box23860_25_gram80 box23860_25_gram97
private theorem box23860_25_gram79_checked : box23860_25_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram79_run box23860_25_gram79_left_eq box23860_25_gram79_right_eq box23860_25_gram80_checked box23860_25_gram97_checked

def box23860_25_gram5 : Tree 12 := .split 0 0x0 1 11 (92861862246818) box23860_25_gram6 box23860_25_gram79
private theorem box23860_25_gram5_checked : box23860_25_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram5_run box23860_25_gram5_left_eq box23860_25_gram5_right_eq box23860_25_gram6_checked box23860_25_gram79_checked

def box23860_25_gram3 : Tree 12 := .split 0 0x0 0 5 (167683250327925) box23860_25_gram4 box23860_25_gram5
private theorem box23860_25_gram3_checked : box23860_25_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram3_run box23860_25_gram3_left_eq box23860_25_gram3_right_eq box23860_25_gram4_checked box23860_25_gram5_checked

def box23860_25_gram1 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (70952902948238) box23860_25_gram2 box23860_25_gram3
private theorem box23860_25_gram1_checked : box23860_25_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram1_run box23860_25_gram1_left_eq box23860_25_gram1_right_eq box23860_25_gram2_checked box23860_25_gram3_checked

def box23860_25_gram134 : Tree 12 := .split 3 0x61b5654054b1 0 5 (188136900128282) box23860_25_gram135 box23860_25_gram140
private theorem box23860_25_gram134_checked : box23860_25_gram134.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram133_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram134_run box23860_25_gram134_left_eq box23860_25_gram134_right_eq box23860_25_gram135_checked box23860_25_gram140_checked

def box23860_25_gram133 : Tree 12 := .split 0 0x0 1 11 (136679780843978) box23860_25_gram134 box23860_25_gram153
private theorem box23860_25_gram133_checked : box23860_25_gram133.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram131_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram133_run box23860_25_gram133_left_eq box23860_25_gram133_right_eq box23860_25_gram134_checked box23860_25_gram153_checked

def box23860_25_gram131 : Tree 12 := .split 0 0x0 0 5 (167683250327925) box23860_25_gram132 box23860_25_gram133
private theorem box23860_25_gram131_checked : box23860_25_gram131.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram130_left = true :=
  Tree.checkToFrom_split_eq box23860_25_gram131_run box23860_25_gram131_left_eq box23860_25_gram131_right_eq box23860_25_gram132_checked box23860_25_gram133_checked

def box23860_25_gram130 : Tree 12 := .split 14 0x50212130321021532130321021532130321021532130321021303210 1 11 (158588740142558) box23860_25_gram131 box23860_25_gram160
private theorem box23860_25_gram130_checked : box23860_25_gram130.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram130_run box23860_25_gram130_left_eq box23860_25_gram130_right_eq box23860_25_gram131_checked box23860_25_gram160_checked

def box23860_25_gram0 : Tree 12 := .split 4 0x2153213032102153 1 11 (114770821545398) box23860_25_gram1 box23860_25_gram130
private theorem box23860_25_gram0_checked : box23860_25_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_start = true :=
  Tree.checkToFrom_split_eq box23860_25_gram0_run box23860_25_gram0_left_eq box23860_25_gram0_right_eq box23860_25_gram1_checked box23860_25_gram130_checked

def box23860_25 : CoherenceTree 12 := .box box23860_25_gram0

theorem box23860_25_checked : box23860_25.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (208405831975173, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (208405831975173, 208590549928640)) (t := box23860_25_gram0)
    box23860_25_start_eq box23860_25_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
