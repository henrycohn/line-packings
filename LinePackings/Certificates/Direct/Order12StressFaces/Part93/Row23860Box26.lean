module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.box23860_26_gram200

/-! # Gram checks for row 23860 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_26_gram8 : Tree 12 := .split 10 0x6052703265404051321061b5425354b121303210 0 5 (178104734153814) box23860_26_gram9 box23860_26_gram16
private theorem box23860_26_gram8_checked : box23860_26_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram8_run box23860_26_gram8_left_eq box23860_26_gram8_right_eq box23860_26_gram9_checked box23860_26_gram16_checked

def box23860_26_gram27 : Tree 12 := .split 5 0x6052654161b061b5b051 0 5 (178104734153814) box23860_26_gram28 box23860_26_gram35
private theorem box23860_26_gram27_checked : box23860_26_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram27_run box23860_26_gram27_left_eq box23860_26_gram27_right_eq box23860_26_gram28_checked box23860_26_gram35_checked

def box23860_26_gram7 : Tree 12 := .split 8 0xb720b251213032107385b05121505310 1 11 (82135460094693) box23860_26_gram8 box23860_26_gram27
private theorem box23860_26_gram7_checked : box23860_26_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram7_run box23860_26_gram7_left_eq box23860_26_gram7_right_eq box23860_26_gram8_checked box23860_26_gram27_checked

def box23860_26_gram49 : Tree 12 := .split 2 0xa5b454b1 0 5 (198551756639342) box23860_26_gram50 box23860_26_gram61
private theorem box23860_26_gram49_checked : box23860_26_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram48_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram49_run box23860_26_gram49_left_eq box23860_26_gram49_right_eq box23860_26_gram50_checked box23860_26_gram61_checked

def box23860_26_gram69 : Tree 12 := .split 6 0xa54161b5a143435195305310 1 11 (87580776893929) box23860_26_gram70 box23860_26_gram77
private theorem box23860_26_gram69_checked : box23860_26_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram68_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram69_run box23860_26_gram69_left_eq box23860_26_gram69_right_eq box23860_26_gram70_checked box23860_26_gram77_checked

def box23860_26_gram84 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (87580776893929) box23860_26_gram85 box23860_26_gram90
private theorem box23860_26_gram84_checked : box23860_26_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram68_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram84_run box23860_26_gram84_left_eq box23860_26_gram84_right_eq box23860_26_gram85_checked box23860_26_gram90_checked

def box23860_26_gram68 : Tree 12 := .split 0 0x0 0 5 (198551756639342) box23860_26_gram69 box23860_26_gram84
private theorem box23860_26_gram68_checked : box23860_26_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram48_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram68_run box23860_26_gram68_left_eq box23860_26_gram68_right_eq box23860_26_gram69_checked box23860_26_gram84_checked

def box23860_26_gram48 : Tree 12 := .split 0 0x0 1 11 (82135460094693) box23860_26_gram49 box23860_26_gram68
private theorem box23860_26_gram48_checked : box23860_26_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram48_run box23860_26_gram48_left_eq box23860_26_gram48_right_eq box23860_26_gram49_checked box23860_26_gram68_checked

def box23860_26_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (188328245396578) box23860_26_gram7 box23860_26_gram48
private theorem box23860_26_gram6_checked : box23860_26_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram6_run box23860_26_gram6_left_eq box23860_26_gram6_right_eq box23860_26_gram7_checked box23860_26_gram48_checked

def box23860_26_gram97 : Tree 12 := .split 4 0x4310405161b554b1 0 5 (178104734153814) box23860_26_gram98 box23860_26_gram103
private theorem box23860_26_gram97_checked : box23860_26_gram97.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram96_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram97_run box23860_26_gram97_left_eq box23860_26_gram97_right_eq box23860_26_gram98_checked box23860_26_gram103_checked

def box23860_26_gram96 : Tree 12 := .split 10 0x21306510321043b061b061b57385b05121505310 1 11 (103916727291639) box23860_26_gram97 box23860_26_gram112
private theorem box23860_26_gram96_checked : box23860_26_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram95_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram96_run box23860_26_gram96_left_eq box23860_26_gram96_right_eq box23860_26_gram97_checked box23860_26_gram112_checked

def box23860_26_gram123 : Tree 12 := .split 6 0xa541a1436052435165405310 1 11 (98471410492402) box23860_26_gram124 box23860_26_gram131
private theorem box23860_26_gram123_checked : box23860_26_gram123.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram122_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram123_run box23860_26_gram123_left_eq box23860_26_gram123_right_eq box23860_26_gram124_checked box23860_26_gram131_checked

def box23860_26_gram136 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (98471410492402) box23860_26_gram137 box23860_26_gram144
private theorem box23860_26_gram136_checked : box23860_26_gram136.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram122_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram136_run box23860_26_gram136_left_eq box23860_26_gram136_right_eq box23860_26_gram137_checked box23860_26_gram144_checked

def box23860_26_gram122 : Tree 12 := .split 1 0x54b1 0 5 (198551756639342) box23860_26_gram123 box23860_26_gram136
private theorem box23860_26_gram122_checked : box23860_26_gram122.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram121_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram122_run box23860_26_gram122_left_eq box23860_26_gram122_right_eq box23860_26_gram123_checked box23860_26_gram136_checked

def box23860_26_gram151 : Tree 12 := .split 2 0xa5b454b1 0 5 (198551756639342) box23860_26_gram152 box23860_26_gram159
private theorem box23860_26_gram151_checked : box23860_26_gram151.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram121_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram151_run box23860_26_gram151_left_eq box23860_26_gram151_right_eq box23860_26_gram152_checked box23860_26_gram159_checked

def box23860_26_gram121 : Tree 12 := .split 0 0x0 1 11 (103916727291639) box23860_26_gram122 box23860_26_gram151
private theorem box23860_26_gram121_checked : box23860_26_gram121.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram95_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram121_run box23860_26_gram121_left_eq box23860_26_gram121_right_eq box23860_26_gram122_checked box23860_26_gram151_checked

def box23860_26_gram95 : Tree 12 := .split 1 0x4381 0 5 (188328245396578) box23860_26_gram96 box23860_26_gram121
private theorem box23860_26_gram95_checked : box23860_26_gram95.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram95_run box23860_26_gram95_left_eq box23860_26_gram95_right_eq box23860_26_gram96_checked box23860_26_gram121_checked

def box23860_26_gram5 : Tree 12 := .split 0 0x0 1 11 (93026093693166) box23860_26_gram6 box23860_26_gram95
private theorem box23860_26_gram5_checked : box23860_26_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram5_run box23860_26_gram5_left_eq box23860_26_gram5_right_eq box23860_26_gram6_checked box23860_26_gram95_checked

def box23860_26_gram3 : Tree 12 := .split 0 0x0 0 5 (167881222911051) box23860_26_gram4 box23860_26_gram5
private theorem box23860_26_gram3_checked : box23860_26_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram3_run box23860_26_gram3_left_eq box23860_26_gram3_right_eq box23860_26_gram4_checked box23860_26_gram5_checked

def box23860_26_gram1 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (71244826496220) box23860_26_gram2 box23860_26_gram3
private theorem box23860_26_gram1_checked : box23860_26_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram1_run box23860_26_gram1_left_eq box23860_26_gram1_right_eq box23860_26_gram2_checked box23860_26_gram3_checked

def box23860_26_gram178 : Tree 12 := .split 1 0x5310 1 11 (125697994488586) box23860_26_gram179 box23860_26_gram188
private theorem box23860_26_gram178_checked : box23860_26_gram178.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram170_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram178_run box23860_26_gram178_left_eq box23860_26_gram178_right_eq box23860_26_gram179_checked box23860_26_gram188_checked

def box23860_26_gram170 : Tree 12 := .split 3 0x61b5654054b1 0 5 (188328245396578) box23860_26_gram171 box23860_26_gram178
private theorem box23860_26_gram170_checked : box23860_26_gram170.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram169_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram170_run box23860_26_gram170_left_eq box23860_26_gram170_right_eq box23860_26_gram171_checked box23860_26_gram178_checked

def box23860_26_gram169 : Tree 12 := .split 1 0x5310 1 11 (136588628087059) box23860_26_gram170 box23860_26_gram193
private theorem box23860_26_gram169_checked : box23860_26_gram169.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram167_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram169_run box23860_26_gram169_left_eq box23860_26_gram169_right_eq box23860_26_gram170_checked box23860_26_gram193_checked

def box23860_26_gram167 : Tree 12 := .split 0 0x0 0 5 (167881222911051) box23860_26_gram168 box23860_26_gram169
private theorem box23860_26_gram167_checked : box23860_26_gram167.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram166_left = true :=
  Tree.checkToFrom_split_eq box23860_26_gram167_run box23860_26_gram167_left_eq box23860_26_gram167_right_eq box23860_26_gram168_checked box23860_26_gram169_checked

def box23860_26_gram166 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (158369895284005) box23860_26_gram167 box23860_26_gram200
private theorem box23860_26_gram166_checked : box23860_26_gram166.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram166_run box23860_26_gram166_left_eq box23860_26_gram166_right_eq box23860_26_gram167_checked box23860_26_gram200_checked

def box23860_26_gram0 : Tree 12 := .split 1 0x2153 1 11 (114807360890113) box23860_26_gram1 box23860_26_gram166
private theorem box23860_26_gram0_checked : box23860_26_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_start = true :=
  Tree.checkToFrom_split_eq box23860_26_gram0_run box23860_26_gram0_left_eq box23860_26_gram0_right_eq box23860_26_gram1_checked box23860_26_gram166_checked

def box23860_26 : CoherenceTree 12 := .box box23860_26_gram0

theorem box23860_26_checked : box23860_26.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (208590549928640, 208775267882106) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208775267882106)) (t := box23860_26_gram0)
    box23860_26_start_eq box23860_26_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
