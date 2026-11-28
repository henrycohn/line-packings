module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.box12864_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.box12864_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.box12864_14_gram30

/-! # Gram checks for row 12864 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12864_14_gram4 : Tree 12 := .split 0 0x0 5 6 (102001286662301) box12864_14_gram5 box12864_14_gram30
private theorem box12864_14_gram4_checked : box12864_14_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram4_run box12864_14_gram4_left_eq box12864_14_gram4_right_eq box12864_14_gram5_checked box12864_14_gram30_checked

def box12864_14_gram0 : Tree 12 := .split 14 0x21303210ba752130321075ba82952130321085b753b7ba75b1732130 4 6 (-119053892000608) box12864_14_gram1 box12864_14_gram4
private theorem box12864_14_gram0_checked : box12864_14_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_start = true :=
  Tree.checkToFrom_split_eq box12864_14_gram0_run box12864_14_gram0_left_eq box12864_14_gram0_right_eq box12864_14_gram1_checked box12864_14_gram4_checked

def box12864_14 : CoherenceTree 12 := .box box12864_14_gram0

theorem box12864_14_checked : box12864_14.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12864_14_gram0)
    box12864_14_start_eq box12864_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
