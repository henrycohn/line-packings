module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.box11663_10_gram126

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_10_gram81 : Tree 12 := .split 2 0x90b66032 3 11 (93197953583196) box11663_10_gram82 box11663_10_gram91
private theorem box11663_10_gram81_checked : box11663_10_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram81_run box11663_10_gram81_left_eq box11663_10_gram81_right_eq box11663_10_gram82_checked box11663_10_gram91_checked

def box11663_10_gram71 : Tree 12 := .split 1 0x96b8 0 11 (100718128811784) box11663_10_gram72 box11663_10_gram81
private theorem box11663_10_gram71_checked : box11663_10_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram71_run box11663_10_gram71_left_eq box11663_10_gram71_right_eq box11663_10_gram72_checked box11663_10_gram81_checked

def box11663_10_gram70 : Tree 12 := .split 0 0x0 8 11 (-69685450903132) box11663_10_gram71 box11663_10_gram102
private theorem box11663_10_gram70_checked : box11663_10_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram70_run box11663_10_gram70_left_eq box11663_10_gram70_right_eq box11663_10_gram71_checked box11663_10_gram102_checked

def box11663_10_gram54 : Tree 12 := .split 0 0x0 3 11 (70267208676881) box11663_10_gram55 box11663_10_gram70
private theorem box11663_10_gram54_checked : box11663_10_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram54_run box11663_10_gram54_left_eq box11663_10_gram54_right_eq box11663_10_gram55_checked box11663_10_gram70_checked

def box11663_10_gram53 : Tree 12 := .split 0 0x0 0 11 (136429311912781) box11663_10_gram54 box11663_10_gram103
private theorem box11663_10_gram53_checked : box11663_10_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram53_run box11663_10_gram53_left_eq box11663_10_gram53_right_eq box11663_10_gram54_checked box11663_10_gram103_checked

def box11663_10_gram29 : Tree 12 := .split 0 0x0 8 11 (-114965182942013) box11663_10_gram30 box11663_10_gram53
private theorem box11663_10_gram29_checked : box11663_10_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram29_run box11663_10_gram29_left_eq box11663_10_gram29_right_eq box11663_10_gram30_checked box11663_10_gram53_checked

def box11663_10_gram28 : Tree 12 := .split 0 0x0 3 11 (116128698489512) box11663_10_gram29 box11663_10_gram126
private theorem box11663_10_gram28_checked : box11663_10_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram28_run box11663_10_gram28_left_eq box11663_10_gram28_right_eq box11663_10_gram29_checked box11663_10_gram126_checked

def box11663_10_gram0 : Tree 12 := .split 9 0x95a43260b5a9b4a9b0637063603290414031 0 11 (65006945710788) box11663_10_gram1 box11663_10_gram28
private theorem box11663_10_gram0_checked : box11663_10_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_start = true :=
  Tree.checkToFrom_split_eq box11663_10_gram0_run box11663_10_gram0_left_eq box11663_10_gram0_right_eq box11663_10_gram1_checked box11663_10_gram28_checked

def box11663_10 : CoherenceTree 12 := .box box11663_10_gram0

theorem box11663_10_checked : box11663_10.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11663_10_gram0)
    box11663_10_start_eq box11663_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
