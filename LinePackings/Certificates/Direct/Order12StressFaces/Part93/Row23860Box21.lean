module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.box23860_21_gram110

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_21_gram7 : Tree 12 := .split 0 0x0 1 11 (80987933427220) box23860_21_gram8 box23860_21_gram17
private theorem box23860_21_gram7_checked : box23860_21_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram7_run box23860_21_gram7_left_eq box23860_21_gram7_right_eq box23860_21_gram8_checked box23860_21_gram17_checked

def box23860_21_gram38 : Tree 12 := .split 1 0x54b1 0 5 (197609677516302) box23860_21_gram39 box23860_21_gram46
private theorem box23860_21_gram38_checked : box23860_21_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram28_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram38_run box23860_21_gram38_left_eq box23860_21_gram38_right_eq box23860_21_gram39_checked box23860_21_gram46_checked

def box23860_21_gram28 : Tree 12 := .split 2 0x95305310 1 11 (80987933427220) box23860_21_gram29 box23860_21_gram38
private theorem box23860_21_gram28_checked : box23860_21_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram28_run box23860_21_gram28_left_eq box23860_21_gram28_right_eq box23860_21_gram29_checked box23860_21_gram38_checked

def box23860_21_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (187367676917831) box23860_21_gram7 box23860_21_gram28
private theorem box23860_21_gram6_checked : box23860_21_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram6_run box23860_21_gram6_left_eq box23860_21_gram6_right_eq box23860_21_gram7_checked box23860_21_gram28_checked

def box23860_21_gram67 : Tree 12 := .split 0 0x0 1 11 (103402865921164) box23860_21_gram68 box23860_21_gram79
private theorem box23860_21_gram67_checked : box23860_21_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram53_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram67_run box23860_21_gram67_left_eq box23860_21_gram67_right_eq box23860_21_gram68_checked box23860_21_gram79_checked

def box23860_21_gram53 : Tree 12 := .split 1 0x4381 0 5 (187367676917831) box23860_21_gram54 box23860_21_gram67
private theorem box23860_21_gram53_checked : box23860_21_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram53_run box23860_21_gram53_left_eq box23860_21_gram53_right_eq box23860_21_gram54_checked box23860_21_gram67_checked

def box23860_21_gram5 : Tree 12 := .split 0 0x0 1 11 (92195399674192) box23860_21_gram6 box23860_21_gram53
private theorem box23860_21_gram5_checked : box23860_21_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram5_run box23860_21_gram5_left_eq box23860_21_gram5_right_eq box23860_21_gram6_checked box23860_21_gram53_checked

def box23860_21_gram3 : Tree 12 := .split 0 0x0 0 5 (166883675720888) box23860_21_gram4 box23860_21_gram5
private theorem box23860_21_gram3_checked : box23860_21_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram3_run box23860_21_gram3_left_eq box23860_21_gram3_right_eq box23860_21_gram4_checked box23860_21_gram5_checked

def box23860_21_gram1 : Tree 12 := .split 8 0x50212130321021532130321021533210 1 11 (69780467180248) box23860_21_gram2 box23860_21_gram3
private theorem box23860_21_gram1_checked : box23860_21_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram1_run box23860_21_gram1_left_eq box23860_21_gram1_right_eq box23860_21_gram2_checked box23860_21_gram3_checked

def box23860_21_gram89 : Tree 12 := .split 0 0x0 1 11 (137025264662080) box23860_21_gram90 box23860_21_gram105
private theorem box23860_21_gram89_checked : box23860_21_gram89.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram87_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram89_run box23860_21_gram89_left_eq box23860_21_gram89_right_eq box23860_21_gram90_checked box23860_21_gram105_checked

def box23860_21_gram87 : Tree 12 := .split 0 0x0 0 5 (166883675720888) box23860_21_gram88 box23860_21_gram89
private theorem box23860_21_gram87_checked : box23860_21_gram87.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram86_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram87_run box23860_21_gram87_left_eq box23860_21_gram87_right_eq box23860_21_gram88_checked box23860_21_gram89_checked

def box23860_21_gram86 : Tree 12 := .split 17 0x32102153213032102153502121303210215321303210215321303210215321303210 1 11 (159440197156024) box23860_21_gram87 box23860_21_gram110
private theorem box23860_21_gram86_checked : box23860_21_gram86.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram86_run box23860_21_gram86_left_eq box23860_21_gram86_right_eq box23860_21_gram87_checked box23860_21_gram110_checked

def box23860_21_gram0 : Tree 12 := .split 5 0x215321303210b1852153 1 11 (114610332168136) box23860_21_gram1 box23860_21_gram86
private theorem box23860_21_gram0_checked : box23860_21_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_start = true :=
  Tree.checkToFrom_split_eq box23860_21_gram0_run box23860_21_gram0_left_eq box23860_21_gram0_right_eq box23860_21_gram1_checked box23860_21_gram86_checked

def box23860_21 : CoherenceTree 12 := .box box23860_21_gram0

theorem box23860_21_checked : box23860_21.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (207666960161307, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (207666960161307, 207851678114774)) (t := box23860_21_gram0)
    box23860_21_start_eq box23860_21_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
