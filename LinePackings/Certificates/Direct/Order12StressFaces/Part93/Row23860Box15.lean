module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.box23860_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.box23860_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.box23860_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.box23860_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.box23860_15_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.box23860_15_gram52

/-! # Gram checks for row 23860 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_15_gram6 : Tree 12 := .split 5 0x4321425354b142513210 0 5 (186202810820252) box23860_15_gram7 box23860_15_gram18
private theorem box23860_15_gram6_checked : box23860_15_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram6_run box23860_15_gram6_left_eq box23860_15_gram6_right_eq box23860_15_gram7_checked box23860_15_gram18_checked

def box23860_15_gram5 : Tree 12 := .split 2 0x21535310 1 11 (91084123580941) box23860_15_gram6 box23860_15_gram31
private theorem box23860_15_gram5_checked : box23860_15_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram5_run box23860_15_gram5_left_eq box23860_15_gram5_right_eq box23860_15_gram6_checked box23860_15_gram31_checked

def box23860_15_gram3 : Tree 12 := .split 3 0x4381845154b1 0 5 (165662251246528) box23860_15_gram4 box23860_15_gram5
private theorem box23860_15_gram3_checked : box23860_15_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram3_run box23860_15_gram3_left_eq box23860_15_gram3_right_eq box23860_15_gram4_checked box23860_15_gram5_checked

def box23860_15_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (67952274218334) box23860_15_gram2 box23860_15_gram3
private theorem box23860_15_gram1_checked : box23860_15_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram1_run box23860_15_gram1_left_eq box23860_15_gram1_right_eq box23860_15_gram2_checked box23860_15_gram3_checked

def box23860_15_gram0 : Tree 12 := .split 11 0x21532130321021532130321021303210215332102153 1 11 (114215972943548) box23860_15_gram1 box23860_15_gram52
private theorem box23860_15_gram0_checked : box23860_15_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_start = true :=
  Tree.checkToFrom_split_eq box23860_15_gram0_run box23860_15_gram0_left_eq box23860_15_gram0_right_eq box23860_15_gram1_checked box23860_15_gram52_checked

def box23860_15 : CoherenceTree 12 := .box box23860_15_gram0

theorem box23860_15_checked : box23860_15.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (206558652440509, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (206558652440509, 206743370393976)) (t := box23860_15_gram0)
    box23860_15_start_eq box23860_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
