module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.box17156_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.box17156_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.box17156_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.box17156_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.box17156_15_gram48

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17156_15_gram4 : Tree 12 := .split 0 0x0 1 2 (53460720508166) box17156_15_gram5 box17156_15_gram26
private theorem box17156_15_gram4_checked : box17156_15_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram4_run box17156_15_gram4_left_eq box17156_15_gram4_right_eq box17156_15_gram5_checked box17156_15_gram26_checked

def box17156_15_gram2 : Tree 12 := .split 0 0x0 1 6 (-165712614131303) box17156_15_gram3 box17156_15_gram4
private theorem box17156_15_gram2_checked : box17156_15_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram2_run box17156_15_gram2_left_eq box17156_15_gram2_right_eq box17156_15_gram3_checked box17156_15_gram4_checked

def box17156_15_gram1 : Tree 12 := .split 0 0x0 1 2 (77045069062731) box17156_15_gram2 box17156_15_gram41
private theorem box17156_15_gram1_checked : box17156_15_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram1_run box17156_15_gram1_left_eq box17156_15_gram1_right_eq box17156_15_gram2_checked box17156_15_gram41_checked

def box17156_15_gram0 : Tree 12 := .split 1 0x7352 1 6 (-121726370613166) box17156_15_gram1 box17156_15_gram48
private theorem box17156_15_gram0_checked : box17156_15_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_start = true :=
  Tree.checkToFrom_split_eq box17156_15_gram0_run box17156_15_gram0_left_eq box17156_15_gram0_right_eq box17156_15_gram1_checked box17156_15_gram48_checked

def box17156_15 : CoherenceTree 12 := .box box17156_15_gram0

theorem box17156_15_checked : box17156_15.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17156_15_gram0)
    box17156_15_start_eq box17156_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
