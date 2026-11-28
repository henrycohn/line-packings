module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.box30597_15_gram112

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_15_gram3 : Tree 12 := .split 1 0x3210 1 10 (117337190423833) box30597_15_gram4 box30597_15_gram17
private theorem box30597_15_gram3_checked : box30597_15_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram3_run box30597_15_gram3_left_eq box30597_15_gram3_right_eq box30597_15_gram4_checked box30597_15_gram17_checked

def box30597_15_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (114214096899535) box30597_15_gram2 box30597_15_gram3
private theorem box30597_15_gram1_checked : box30597_15_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram1_run box30597_15_gram1_left_eq box30597_15_gram1_right_eq box30597_15_gram2_checked box30597_15_gram3_checked

def box30597_15_gram51 : Tree 12 := .split 60 0x7385427521757154715270526052547140515021857053702175807571547152547121757154547150217154715254716350217571547152705260525471b321502132705320312021757154b1a2715270525471502132702175a2657154715270525471a621502121757154a4b264527152547121757152 1 10 (194305246445171) box30597_15_gram52 box30597_15_gram53
private theorem box30597_15_gram51_checked : box30597_15_gram51.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram51_run box30597_15_gram51_left_eq box30597_15_gram51_right_eq box30597_15_gram52_checked box30597_15_gram53_checked

def box30597_15_gram49 : Tree 12 := .split 1 0xa451 1 2 (85764612199986) box30597_15_gram50 box30597_15_gram51
private theorem box30597_15_gram49_checked : box30597_15_gram49.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram49_run box30597_15_gram49_left_eq box30597_15_gram49_right_eq box30597_15_gram50_checked box30597_15_gram51_checked

def box30597_15_gram47 : Tree 12 := .split 8 0x71545471715454717154547171522160 1 10 (178911635240903) box30597_15_gram48 box30597_15_gram49
private theorem box30597_15_gram47_checked : box30597_15_gram47.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram47_run box30597_15_gram47_left_eq box30597_15_gram47_right_eq box30597_15_gram48_checked box30597_15_gram49_checked

def box30597_15_gram85 : Tree 12 := .split 2 0x54717152 1 10 (194305246445171) box30597_15_gram86 box30597_15_gram97
private theorem box30597_15_gram85_checked : box30597_15_gram85.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram85_run box30597_15_gram85_left_eq box30597_15_gram85_right_eq box30597_15_gram86_checked box30597_15_gram97_checked

def box30597_15_gram84 : Tree 12 := .split 0 0x0 1 2 (139078078831328) box30597_15_gram85 box30597_15_gram112
private theorem box30597_15_gram84_checked : box30597_15_gram84.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram84_run box30597_15_gram84_left_eq box30597_15_gram84_right_eq box30597_15_gram85_checked box30597_15_gram112_checked

def box30597_15_gram58 : Tree 12 := .split 1 0x3210 1 10 (178911635240903) box30597_15_gram59 box30597_15_gram84
private theorem box30597_15_gram58_checked : box30597_15_gram58.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram58_run box30597_15_gram58_left_eq box30597_15_gram58_right_eq box30597_15_gram59_checked box30597_15_gram84_checked

def box30597_15_gram46 : Tree 12 := .split 2 0xb1a5a451 1 2 (112048712844270) box30597_15_gram47 box30597_15_gram58
private theorem box30597_15_gram46_checked : box30597_15_gram46.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram46_run box30597_15_gram46_left_eq box30597_15_gram46_right_eq box30597_15_gram47_checked box30597_15_gram58_checked

def box30597_15_gram0 : Tree 12 := .split 6 0xa675a1752175a7b2b5a2b062 1 10 (148124412832368) box30597_15_gram1 box30597_15_gram46
private theorem box30597_15_gram0_checked : box30597_15_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_start = true :=
  Tree.checkToFrom_split_eq box30597_15_gram0_run box30597_15_gram0_left_eq box30597_15_gram0_right_eq box30597_15_gram1_checked box30597_15_gram46_checked

def box30597_15 : CoherenceTree 12 := .box box30597_15_gram0

theorem box30597_15_checked : box30597_15.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30597_15_gram0)
    box30597_15_start_eq box30597_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
