module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14.box30204_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14.box30204_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14.box30204_14_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14.box30204_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14.box30204_14_gram42

/-! # Gram checks for row 30204 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30204_14_gram2 : Tree 12 := .split 7 0x4063607240313140769393a6a364 3 4 (42487311703704) box30204_14_gram3 box30204_14_gram6
private theorem box30204_14_gram2_checked : box30204_14_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30204_14_gram2_run box30204_14_gram2_left_eq box30204_14_gram2_right_eq box30204_14_gram3_checked box30204_14_gram6_checked

def box30204_14_gram15 : Tree 12 := .split 0 0x0 3 4 (67709191203908) box30204_14_gram16 box30204_14_gram31
private theorem box30204_14_gram15_checked : box30204_14_gram15.checkToFrom row30204Orientation.signs (fun _ => false) box30204_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_14_gram15_run box30204_14_gram15_left_eq box30204_14_gram15_right_eq box30204_14_gram16_checked box30204_14_gram31_checked

def box30204_14_gram1 : Tree 12 := .split 1 0xa394 3 4 (55098251453806) box30204_14_gram2 box30204_14_gram15
private theorem box30204_14_gram1_checked : box30204_14_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_14_gram1_run box30204_14_gram1_left_eq box30204_14_gram1_right_eq box30204_14_gram2_checked box30204_14_gram15_checked

def box30204_14_gram0 : Tree 12 := .split 5 0x9864439798a642a66194 3 4 (80320130954010) box30204_14_gram1 box30204_14_gram42
private theorem box30204_14_gram0_checked : box30204_14_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_14_start = true :=
  Tree.checkToFrom_split_eq box30204_14_gram0_run box30204_14_gram0_left_eq box30204_14_gram0_right_eq box30204_14_gram1_checked box30204_14_gram42_checked

def box30204_14 : CoherenceTree 12 := .box box30204_14_gram0

theorem box30204_14_checked : box30204_14.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30204_14_gram0)
    box30204_14_start_eq box30204_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
