module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07.box11663_7_gram124

/-! # Gram checks for row 11663 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_7_gram50 : Tree 12 := .split 0 0x0 3 11 (67545793703079) box11663_7_gram51 box11663_7_gram66
private theorem box11663_7_gram50_checked : box11663_7_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram50_run box11663_7_gram50_left_eq box11663_7_gram50_right_eq box11663_7_gram51_checked box11663_7_gram66_checked

def box11663_7_gram49 : Tree 12 := .split 0 0x0 0 11 (132992895615604) box11663_7_gram50 box11663_7_gram95
private theorem box11663_7_gram49_checked : box11663_7_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram49_run box11663_7_gram49_left_eq box11663_7_gram49_right_eq box11663_7_gram50_checked box11663_7_gram95_checked

def box11663_7_gram31 : Tree 12 := .split 0 0x0 8 11 (-113944985933378) box11663_7_gram32 box11663_7_gram49
private theorem box11663_7_gram31_checked : box11663_7_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_7_gram31_run box11663_7_gram31_left_eq box11663_7_gram31_right_eq box11663_7_gram32_checked box11663_7_gram49_checked

def box11663_7_gram118 : Tree 12 := .split 5 0x93b66083a3b763b7b263 0 11 (132992895615604) box11663_7_gram119 box11663_7_gram124
private theorem box11663_7_gram118_checked : box11663_7_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram118_run box11663_7_gram118_left_eq box11663_7_gram118_right_eq box11663_7_gram119_checked box11663_7_gram124_checked

def box11663_7_gram30 : Tree 12 := .split 0 0x0 3 11 (113944985933378) box11663_7_gram31 box11663_7_gram118
private theorem box11663_7_gram30_checked : box11663_7_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_7_gram30_run box11663_7_gram30_left_eq box11663_7_gram30_right_eq box11663_7_gram31_checked box11663_7_gram118_checked

def box11663_7_gram0 : Tree 12 := .split 11 0x3260a49595a4b4a99687a4957263b063603290414031 0 11 (59242420837233) box11663_7_gram1 box11663_7_gram30
private theorem box11663_7_gram0_checked : box11663_7_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_7_start = true :=
  Tree.checkToFrom_split_eq box11663_7_gram0_run box11663_7_gram0_left_eq box11663_7_gram0_right_eq box11663_7_gram1_checked box11663_7_gram30_checked

def box11663_7 : CoherenceTree 12 := .box box11663_7_gram0

theorem box11663_7_checked : box11663_7.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11663_7_gram0)
    box11663_7_start_eq box11663_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
