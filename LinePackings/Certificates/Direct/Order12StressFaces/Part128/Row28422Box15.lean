module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.box28422_15_gram66

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28422_15_gram7 : Tree 12 := .split 1 0x97a4 0 7 (164743236225479) box28422_15_gram8 box28422_15_gram13
private theorem box28422_15_gram7_checked : box28422_15_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram7_run box28422_15_gram7_left_eq box28422_15_gram7_right_eq box28422_15_gram8_checked box28422_15_gram13_checked

def box28422_15_gram41 : Tree 12 := .split 1 0x42a7 0 7 (187221046937459) box28422_15_gram42 box28422_15_gram49
private theorem box28422_15_gram41_checked : box28422_15_gram41.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram41_run box28422_15_gram41_left_eq box28422_15_gram41_right_eq box28422_15_gram42_checked box28422_15_gram49_checked

def box28422_15_gram40 : Tree 12 := .split 6 0x978171909781974071407120 4 7 (-74831993377562) box28422_15_gram41 box28422_15_gram66
private theorem box28422_15_gram40_checked : box28422_15_gram40.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram40_run box28422_15_gram40_left_eq box28422_15_gram40_right_eq box28422_15_gram41_checked box28422_15_gram66_checked

def box28422_15_gram32 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box28422_15_gram33 box28422_15_gram40
private theorem box28422_15_gram32_checked : box28422_15_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram32_run box28422_15_gram32_left_eq box28422_15_gram32_right_eq box28422_15_gram33_checked box28422_15_gram40_checked

def box28422_15_gram6 : Tree 12 := .split 0 0x0 4 7 (-119787614801521) box28422_15_gram7 box28422_15_gram32
private theorem box28422_15_gram6_checked : box28422_15_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram6_run box28422_15_gram6_left_eq box28422_15_gram6_right_eq box28422_15_gram7_checked box28422_15_gram32_checked

def box28422_15_gram0 : Tree 12 := .split 6 0x54a3a0439043953121303210 0 7 (119787614801520) box28422_15_gram1 box28422_15_gram6
private theorem box28422_15_gram0_checked : box28422_15_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_start = true :=
  Tree.checkToFrom_split_eq box28422_15_gram0_run box28422_15_gram0_left_eq box28422_15_gram0_right_eq box28422_15_gram1_checked box28422_15_gram6_checked

def box28422_15 : CoherenceTree 12 := .box box28422_15_gram0

theorem box28422_15_checked : box28422_15.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box28422_15_gram0)
    box28422_15_start_eq box28422_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
