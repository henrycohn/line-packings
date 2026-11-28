module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.box23791_14_gram74

/-! # Gram checks for row 23791 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23791_14_gram5 : Tree 12 := .split 0 0x0 1 2 (88609562211888) box23791_14_gram6 box23791_14_gram23
private theorem box23791_14_gram5_checked : box23791_14_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram5_run box23791_14_gram5_left_eq box23791_14_gram5_right_eq box23791_14_gram6_checked box23791_14_gram23_checked

def box23791_14_gram1 : Tree 12 := .split 11 0x70828061213032106152213032102130321021303210 0 7 (85722737773445) box23791_14_gram2 box23791_14_gram5
private theorem box23791_14_gram1_checked : box23791_14_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram1_run box23791_14_gram1_left_eq box23791_14_gram1_right_eq box23791_14_gram2_checked box23791_14_gram5_checked

def box23791_14_gram41 : Tree 12 := .split 0 0x0 1 2 (88609562211888) box23791_14_gram42 box23791_14_gram53
private theorem box23791_14_gram41_checked : box23791_14_gram41.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram41_run box23791_14_gram41_left_eq box23791_14_gram41_right_eq box23791_14_gram42_checked box23791_14_gram53_checked

def box23791_14_gram64 : Tree 12 := .split 0 0x0 1 2 (88609562211888) box23791_14_gram65 box23791_14_gram74
private theorem box23791_14_gram64_checked : box23791_14_gram64.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram64_run box23791_14_gram64_left_eq box23791_14_gram64_right_eq box23791_14_gram65_checked box23791_14_gram74_checked

def box23791_14_gram40 : Tree 12 := .split 0 0x0 0 7 (168127172995199) box23791_14_gram41 box23791_14_gram64
private theorem box23791_14_gram40_checked : box23791_14_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram40_run box23791_14_gram40_left_eq box23791_14_gram40_right_eq box23791_14_gram41_checked box23791_14_gram64_checked

def box23791_14_gram0 : Tree 12 := .split 3 0x216573822160 0 7 (126924924247892) box23791_14_gram1 box23791_14_gram40
private theorem box23791_14_gram0_checked : box23791_14_gram0.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_start = true :=
  Tree.checkToFrom_split_eq box23791_14_gram0_run box23791_14_gram0_left_eq box23791_14_gram0_right_eq box23791_14_gram1_checked box23791_14_gram40_checked

def box23791_14 : CoherenceTree 12 := .box box23791_14_gram0

theorem box23791_14_checked : box23791_14.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23791Pattern) (s := row23791Orientation.signs) (cuts := row23791Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23791_14_gram0)
    box23791_14_start_eq box23791_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
