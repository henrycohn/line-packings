module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.box30597_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.box30597_10_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.box30597_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.box30597_10_gram52

/-! # Gram checks for row 30597 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_10_gram34 : Tree 12 := .split 1 0x3210 1 10 (173050453647671) box30597_10_gram35 box30597_10_gram52
private theorem box30597_10_gram34_checked : box30597_10_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram34_run box30597_10_gram34_left_eq box30597_10_gram34_right_eq box30597_10_gram35_checked box30597_10_gram52_checked

def box30597_10_gram30 : Tree 12 := .split 2 0xb1a581a5 1 2 (112823174455430) box30597_10_gram31 box30597_10_gram34
private theorem box30597_10_gram30_checked : box30597_10_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram30_run box30597_10_gram30_left_eq box30597_10_gram30_right_eq box30597_10_gram31_checked box30597_10_gram34_checked

def box30597_10_gram0 : Tree 12 := .split 12 0x71545471b576a675a475a17521757154a7b2b7a254712160 1 10 (138249229180568) box30597_10_gram1 box30597_10_gram30
private theorem box30597_10_gram0_checked : box30597_10_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_start = true :=
  Tree.checkToFrom_split_eq box30597_10_gram0_run box30597_10_gram0_left_eq box30597_10_gram0_right_eq box30597_10_gram1_checked box30597_10_gram30_checked

def box30597_10 : CoherenceTree 12 := .box box30597_10_gram0

theorem box30597_10_checked : box30597_10.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30597_10_gram0)
    box30597_10_start_eq box30597_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
