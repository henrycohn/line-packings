module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.box23860_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.box23860_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.box23860_11_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.box23860_11_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.box23860_11_gram40

/-! # Gram checks for row 23860 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_11_gram7 : Tree 12 := .split 0 0x0 1 11 (89453929917238) box23860_11_gram8 box23860_11_gram25
private theorem box23860_11_gram7_checked : box23860_11_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram7_run box23860_11_gram7_left_eq box23860_11_gram7_right_eq box23860_11_gram8_checked box23860_11_gram25_checked

def box23860_11_gram5 : Tree 12 := .split 3 0x4381845154b1 0 5 (164834016150082) box23860_11_gram6 box23860_11_gram7
private theorem box23860_11_gram5_checked : box23860_11_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram5_run box23860_11_gram5_left_eq box23860_11_gram5_right_eq box23860_11_gram6_checked box23860_11_gram7_checked

def box23860_11_gram1 : Tree 12 := .split 9 0x213032102153502121303210215321303210 1 11 (66143816184664) box23860_11_gram2 box23860_11_gram5
private theorem box23860_11_gram1_checked : box23860_11_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram1_run box23860_11_gram1_left_eq box23860_11_gram1_right_eq box23860_11_gram2_checked box23860_11_gram5_checked

def box23860_11_gram0 : Tree 12 := .split 8 0x21532130321021532130321021532130 1 11 (112764043649813) box23860_11_gram1 box23860_11_gram40
private theorem box23860_11_gram0_checked : box23860_11_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_start = true :=
  Tree.checkToFrom_split_eq box23860_11_gram0_run box23860_11_gram0_left_eq box23860_11_gram0_right_eq box23860_11_gram1_checked box23860_11_gram40_checked

def box23860_11 : CoherenceTree 12 := .box box23860_11_gram0

theorem box23860_11_checked : box23860_11.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (205819780626643, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (205819780626643, 206004498580110)) (t := box23860_11_gram0)
    box23860_11_start_eq box23860_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
