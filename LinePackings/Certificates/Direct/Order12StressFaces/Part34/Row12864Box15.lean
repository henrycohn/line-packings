module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.box12864_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.box12864_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.box12864_15_gram30

/-! # Gram checks for row 12864 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12864_15_gram4 : Tree 12 := .split 0 0x0 5 6 (101815353561897) box12864_15_gram5 box12864_15_gram30
private theorem box12864_15_gram4_checked : box12864_15_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram4_run box12864_15_gram4_left_eq box12864_15_gram4_right_eq box12864_15_gram5_checked box12864_15_gram30_checked

def box12864_15_gram0 : Tree 12 := .split 14 0x21303210213032108295ba752130321075ba85b753b7ba75b1732130 4 6 (-119787614801521) box12864_15_gram1 box12864_15_gram4
private theorem box12864_15_gram0_checked : box12864_15_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_start = true :=
  Tree.checkToFrom_split_eq box12864_15_gram0_run box12864_15_gram0_left_eq box12864_15_gram0_right_eq box12864_15_gram1_checked box12864_15_gram4_checked

def box12864_15 : CoherenceTree 12 := .box box12864_15_gram0

theorem box12864_15_checked : box12864_15.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12864_15_gram0)
    box12864_15_start_eq box12864_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
