module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.box12266_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.box12266_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.box12266_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.box12266_15_gram92

/-! # Gram checks for row 12266 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12266_15_gram2 : Tree 12 := .split 0 0x0 3 6 (115344141586572) box12266_15_gram3 box12266_15_gram50
private theorem box12266_15_gram2_checked : box12266_15_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram2_run box12266_15_gram2_left_eq box12266_15_gram2_right_eq box12266_15_gram3_checked box12266_15_gram50_checked

def box12266_15_gram1 : Tree 12 := .split 1 0x7431 4 6 (-119787614801521) box12266_15_gram2 box12266_15_gram75
private theorem box12266_15_gram1_checked : box12266_15_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram1_run box12266_15_gram1_left_eq box12266_15_gram1_right_eq box12266_15_gram2_checked box12266_15_gram75_checked

def box12266_15_gram0 : Tree 12 := .split 11 0x32102130321021303210213032106397a7b221303210 3 4 (119787614801520) box12266_15_gram1 box12266_15_gram92
private theorem box12266_15_gram0_checked : box12266_15_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_start = true :=
  Tree.checkToFrom_split_eq box12266_15_gram0_run box12266_15_gram0_left_eq box12266_15_gram0_right_eq box12266_15_gram1_checked box12266_15_gram92_checked

def box12266_15 : CoherenceTree 12 := .box box12266_15_gram0

theorem box12266_15_checked : box12266_15.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12266_15_gram0)
    box12266_15_start_eq box12266_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
