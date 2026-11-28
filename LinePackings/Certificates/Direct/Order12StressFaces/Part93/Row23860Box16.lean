module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.box23860_16_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.box23860_16_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.box23860_16_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.box23860_16_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.box23860_16_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.box23860_16_gram56

/-! # Gram checks for row 23860 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_16_gram6 : Tree 12 := .split 6 0x4321425354b1425121303210 0 5 (186397842861899) box23860_16_gram7 box23860_16_gram18
private theorem box23860_16_gram6_checked : box23860_16_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram6_run box23860_16_gram6_left_eq box23860_16_gram6_right_eq box23860_16_gram7_checked box23860_16_gram18_checked

def box23860_16_gram5 : Tree 12 := .split 2 0x21535310 1 11 (91341859771228) box23860_16_gram6 box23860_16_gram33
private theorem box23860_16_gram5_checked : box23860_16_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram5_run box23860_16_gram5_left_eq box23860_16_gram5_right_eq box23860_16_gram6_checked box23860_16_gram33_checked

def box23860_16_gram3 : Tree 12 := .split 3 0x4381845154b1 0 5 (165867597376356) box23860_16_gram4 box23860_16_gram5
private theorem box23860_16_gram3_checked : box23860_16_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram3_run box23860_16_gram3_left_eq box23860_16_gram3_right_eq box23860_16_gram4_checked box23860_16_gram5_checked

def box23860_16_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (68304917980183) box23860_16_gram2 box23860_16_gram3
private theorem box23860_16_gram1_checked : box23860_16_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram1_run box23860_16_gram1_left_eq box23860_16_gram1_right_eq box23860_16_gram2_checked box23860_16_gram3_checked

def box23860_16_gram0 : Tree 12 := .split 9 0x215321303210215321303210215321303210 1 11 (114378801562274) box23860_16_gram1 box23860_16_gram56
private theorem box23860_16_gram0_checked : box23860_16_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_start = true :=
  Tree.checkToFrom_split_eq box23860_16_gram0_run box23860_16_gram0_left_eq box23860_16_gram0_right_eq box23860_16_gram1_checked box23860_16_gram56_checked

def box23860_16 : CoherenceTree 12 := .box box23860_16_gram0

theorem box23860_16_checked : box23860_16.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (206743370393976, 206928088347442) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 206928088347442)) (t := box23860_16_gram0)
    box23860_16_start_eq box23860_16_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
