module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.box23860_23_gram128

/-! # Gram checks for row 23860 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_23_gram7 : Tree 12 := .split 0 0x0 1 11 (81449062876890) box23860_23_gram8 box23860_23_gram19
private theorem box23860_23_gram7_checked : box23860_23_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram7_run box23860_23_gram7_left_eq box23860_23_gram7_right_eq box23860_23_gram8_checked box23860_23_gram19_checked

def box23860_23_gram44 : Tree 12 := .split 1 0x54b1 0 5 (197987080706635) box23860_23_gram45 box23860_23_gram52
private theorem box23860_23_gram44_checked : box23860_23_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram32_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram44_run box23860_23_gram44_left_eq box23860_23_gram44_right_eq box23860_23_gram45_checked box23860_23_gram52_checked

def box23860_23_gram32 : Tree 12 := .split 0 0x0 1 11 (81449062876890) box23860_23_gram33 box23860_23_gram44
private theorem box23860_23_gram32_checked : box23860_23_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram32_run box23860_23_gram32_left_eq box23860_23_gram32_right_eq box23860_23_gram33_checked box23860_23_gram44_checked

def box23860_23_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (187753047391564) box23860_23_gram7 box23860_23_gram32
private theorem box23860_23_gram6_checked : box23860_23_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram6_run box23860_23_gram6_left_eq box23860_23_gram6_right_eq box23860_23_gram7_checked box23860_23_gram32_checked

def box23860_23_gram76 : Tree 12 := .split 3 0x845161b554b1 0 5 (197987080706635) box23860_23_gram77 box23860_23_gram84
private theorem box23860_23_gram76_checked : box23860_23_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram75_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram76_run box23860_23_gram76_left_eq box23860_23_gram76_right_eq box23860_23_gram77_checked box23860_23_gram84_checked

def box23860_23_gram75 : Tree 12 := .split 0 0x0 1 11 (103611958626662) box23860_23_gram76 box23860_23_gram91
private theorem box23860_23_gram75_checked : box23860_23_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram59_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram75_run box23860_23_gram75_left_eq box23860_23_gram75_right_eq box23860_23_gram76_checked box23860_23_gram91_checked

def box23860_23_gram59 : Tree 12 := .split 1 0x4381 0 5 (187753047391564) box23860_23_gram60 box23860_23_gram75
private theorem box23860_23_gram59_checked : box23860_23_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram59_run box23860_23_gram59_left_eq box23860_23_gram59_right_eq box23860_23_gram60_checked box23860_23_gram75_checked

def box23860_23_gram5 : Tree 12 := .split 0 0x0 1 11 (92530510751776) box23860_23_gram6 box23860_23_gram59
private theorem box23860_23_gram5_checked : box23860_23_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram5_run box23860_23_gram5_left_eq box23860_23_gram5_right_eq box23860_23_gram6_checked box23860_23_gram59_checked

def box23860_23_gram3 : Tree 12 := .split 0 0x0 0 5 (167284980761421) box23860_23_gram4 box23860_23_gram5
private theorem box23860_23_gram3_checked : box23860_23_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram3_run box23860_23_gram3_left_eq box23860_23_gram3_right_eq box23860_23_gram4_checked box23860_23_gram5_checked

def box23860_23_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153321021303210 1 11 (70367615002005) box23860_23_gram2 box23860_23_gram3
private theorem box23860_23_gram1_checked : box23860_23_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram1_run box23860_23_gram1_left_eq box23860_23_gram1_right_eq box23860_23_gram2_checked box23860_23_gram3_checked

def box23860_23_gram103 : Tree 12 := .split 0 0x0 1 11 (136856302251319) box23860_23_gram104 box23860_23_gram121
private theorem box23860_23_gram103_checked : box23860_23_gram103.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram101_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram103_run box23860_23_gram103_left_eq box23860_23_gram103_right_eq box23860_23_gram104_checked box23860_23_gram121_checked

def box23860_23_gram101 : Tree 12 := .split 0 0x0 0 5 (167284980761421) box23860_23_gram102 box23860_23_gram103
private theorem box23860_23_gram101_checked : box23860_23_gram101.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram100_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram101_run box23860_23_gram101_left_eq box23860_23_gram101_right_eq box23860_23_gram102_checked box23860_23_gram103_checked

def box23860_23_gram100 : Tree 12 := .split 17 0x32102153502121303210215321303210215321303210215321303210215321303210 1 11 (159019198001091) box23860_23_gram101 box23860_23_gram128
private theorem box23860_23_gram100_checked : box23860_23_gram100.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram100_run box23860_23_gram100_left_eq box23860_23_gram100_right_eq box23860_23_gram101_checked box23860_23_gram128_checked

def box23860_23_gram0 : Tree 12 := .split 5 0x21532130321021532130 1 11 (114693406501548) box23860_23_gram1 box23860_23_gram100
private theorem box23860_23_gram0_checked : box23860_23_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_start = true :=
  Tree.checkToFrom_split_eq box23860_23_gram0_run box23860_23_gram0_left_eq box23860_23_gram0_right_eq box23860_23_gram1_checked box23860_23_gram100_checked

def box23860_23 : CoherenceTree 12 := .box box23860_23_gram0

theorem box23860_23_checked : box23860_23.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (208036396068240, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (208036396068240, 208221114021707)) (t := box23860_23_gram0)
    box23860_23_start_eq box23860_23_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
