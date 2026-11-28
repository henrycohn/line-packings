module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.box30243_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.box30243_15_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.box30243_15_gram34

/-! # Gram checks for row 30243 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30243_15_gram1 : Tree 12 := .split 0 0x0 3 4 (8002309846043) box30243_15_gram2 box30243_15_gram9
private theorem box30243_15_gram1_checked : box30243_15_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram1_run box30243_15_gram1_left_eq box30243_15_gram1_right_eq box30243_15_gram2_checked box30243_15_gram9_checked

def box30243_15_gram0 : Tree 12 := .split 4 0x6153605343813180 3 4 (75234492447175) box30243_15_gram1 box30243_15_gram34
private theorem box30243_15_gram0_checked : box30243_15_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_start = true :=
  Tree.checkToFrom_split_eq box30243_15_gram0_run box30243_15_gram0_left_eq box30243_15_gram0_right_eq box30243_15_gram1_checked box30243_15_gram34_checked

def box30243_15 : CoherenceTree 12 := .box box30243_15_gram0

theorem box30243_15_checked : box30243_15.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30243_15_gram0)
    box30243_15_start_eq box30243_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
