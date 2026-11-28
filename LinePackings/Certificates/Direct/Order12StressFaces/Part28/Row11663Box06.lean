module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.box11663_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.box11663_6_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.box11663_6_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.box11663_6_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.box11663_6_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.box11663_6_gram120

/-! # Gram checks for row 11663 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_6_gram51 : Tree 12 := .split 0 0x0 0 11 (131876873571902) box11663_6_gram52 box11663_6_gram93
private theorem box11663_6_gram51_checked : box11663_6_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram51_run box11663_6_gram51_left_eq box11663_6_gram51_right_eq box11663_6_gram52_checked box11663_6_gram93_checked

def box11663_6_gram31 : Tree 12 := .split 0 0x0 8 11 (-113219021286511) box11663_6_gram32 box11663_6_gram51
private theorem box11663_6_gram31_checked : box11663_6_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram31_run box11663_6_gram31_left_eq box11663_6_gram31_right_eq box11663_6_gram32_checked box11663_6_gram51_checked

def box11663_6_gram114 : Tree 12 := .split 4 0x6083a3b763b7b263 0 11 (131876873571902) box11663_6_gram115 box11663_6_gram120
private theorem box11663_6_gram114_checked : box11663_6_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram114_run box11663_6_gram114_left_eq box11663_6_gram114_right_eq box11663_6_gram115_checked box11663_6_gram120_checked

def box11663_6_gram30 : Tree 12 := .split 0 0x0 3 11 (113219021286510) box11663_6_gram31 box11663_6_gram114
private theorem box11663_6_gram30_checked : box11663_6_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram30_run box11663_6_gram30_left_eq box11663_6_gram30_right_eq box11663_6_gram31_checked box11663_6_gram114_checked

def box11663_6_gram0 : Tree 12 := .split 8 0x3260b4a9968795a4b063603290414031 0 11 (57379812656762) box11663_6_gram1 box11663_6_gram30
private theorem box11663_6_gram0_checked : box11663_6_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_start = true :=
  Tree.checkToFrom_split_eq box11663_6_gram0_run box11663_6_gram0_left_eq box11663_6_gram0_right_eq box11663_6_gram1_checked box11663_6_gram30_checked

def box11663_6 : CoherenceTree 12 := .box box11663_6_gram0

theorem box11663_6_checked : box11663_6.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11663_6_gram0)
    box11663_6_start_eq box11663_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
