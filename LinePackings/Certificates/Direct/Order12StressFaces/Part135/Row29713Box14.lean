module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.box29713_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.box29713_14_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.box29713_14_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.box29713_14_gram38

/-! # Gram checks for row 29713 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29713_14_gram13 : Tree 12 := .split 0 0x0 1 10 (74288966524605) box29713_14_gram14 box29713_14_gram15
private theorem box29713_14_gram13_checked : box29713_14_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram13_run box29713_14_gram13_left_eq box29713_14_gram13_right_eq box29713_14_gram14_checked box29713_14_gram15_checked

def box29713_14_gram1 : Tree 12 := .split 0 0x0 5 10 (-95292832497081) box29713_14_gram2 box29713_14_gram13
private theorem box29713_14_gram1_checked : box29713_14_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram1_run box29713_14_gram1_left_eq box29713_14_gram1_right_eq box29713_14_gram2_checked box29713_14_gram13_checked

def box29713_14_gram0 : Tree 12 := .split 4 0xb0a7a8645263a470 1 10 (115860414218537) box29713_14_gram1 box29713_14_gram38
private theorem box29713_14_gram0_checked : box29713_14_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_start = true :=
  Tree.checkToFrom_split_eq box29713_14_gram0_run box29713_14_gram0_left_eq box29713_14_gram0_right_eq box29713_14_gram1_checked box29713_14_gram38_checked

def box29713_14 : CoherenceTree 12 := .box box29713_14_gram0

theorem box29713_14_checked : box29713_14.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29713_14_gram0)
    box29713_14_start_eq box29713_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
