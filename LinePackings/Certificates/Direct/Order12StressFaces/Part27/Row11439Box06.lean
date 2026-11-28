module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.box11439_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.box11439_6_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.box11439_6_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.box11439_6_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.box11439_6_gram74

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_6_gram18 : Tree 12 := .split 0 0x0 3 5 (-66641564686245) box11439_6_gram19 box11439_6_gram40
private theorem box11439_6_gram18_checked : box11439_6_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram18_run box11439_6_gram18_left_eq box11439_6_gram18_right_eq box11439_6_gram19_checked box11439_6_gram40_checked

def box11439_6_gram17 : Tree 12 := .split 0 0x0 0 5 (113065928756824) box11439_6_gram18 box11439_6_gram55
private theorem box11439_6_gram17_checked : box11439_6_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram17_run box11439_6_gram17_left_eq box11439_6_gram17_right_eq box11439_6_gram18_checked box11439_6_gram55_checked

def box11439_6_gram16 : Tree 12 := .split 0 0x0 3 10 (-113219021286511) box11439_6_gram17 box11439_6_gram74
private theorem box11439_6_gram16_checked : box11439_6_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram16_run box11439_6_gram16_left_eq box11439_6_gram16_right_eq box11439_6_gram17_checked box11439_6_gram74_checked

def box11439_6_gram0 : Tree 12 := .split 4 0x4031213063723270 3 5 (-113219021286511) box11439_6_gram1 box11439_6_gram16
private theorem box11439_6_gram0_checked : box11439_6_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_start = true :=
  Tree.checkToFrom_split_eq box11439_6_gram0_run box11439_6_gram0_left_eq box11439_6_gram0_right_eq box11439_6_gram1_checked box11439_6_gram16_checked

def box11439_6 : CoherenceTree 12 := .box box11439_6_gram0

theorem box11439_6_checked : box11439_6.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11439_6_gram0)
    box11439_6_start_eq box11439_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
