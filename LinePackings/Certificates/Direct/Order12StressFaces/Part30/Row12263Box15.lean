module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.box12263_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.box12263_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.box12263_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.box12263_15_gram94

/-! # Gram checks for row 12263 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12263_15_gram23 : Tree 12 := .split 0 0x0 6 8 (-74831993377562) box12263_15_gram24 box12263_15_gram61
private theorem box12263_15_gram23_checked : box12263_15_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram23_run box12263_15_gram23_left_eq box12263_15_gram23_right_eq box12263_15_gram24_checked box12263_15_gram61_checked

def box12263_15_gram22 : Tree 12 := .split 0 0x0 8 11 (-119787614801521) box12263_15_gram23 box12263_15_gram94
private theorem box12263_15_gram22_checked : box12263_15_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram22_run box12263_15_gram22_left_eq box12263_15_gram22_right_eq box12263_15_gram23_checked box12263_15_gram94_checked

def box12263_15_gram0 : Tree 12 := .split 12 0x2130321021303210213032102130649792b672b6b976a974 6 8 (-119787614801521) box12263_15_gram1 box12263_15_gram22
private theorem box12263_15_gram0_checked : box12263_15_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_start = true :=
  Tree.checkToFrom_split_eq box12263_15_gram0_run box12263_15_gram0_left_eq box12263_15_gram0_right_eq box12263_15_gram1_checked box12263_15_gram22_checked

def box12263_15 : CoherenceTree 12 := .box box12263_15_gram0

theorem box12263_15_checked : box12263_15.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12263_15_gram0)
    box12263_15_start_eq box12263_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
