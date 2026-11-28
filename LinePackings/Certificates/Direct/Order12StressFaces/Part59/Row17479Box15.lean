module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.box17479_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.box17479_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.box17479_15_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.box17479_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.box17479_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.box17479_15_gram30

/-! # Gram checks for row 17479 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17479_15_gram8 : Tree 12 := .split 3 0x946060524051 1 5 (99472926390172) box17479_15_gram9 box17479_15_gram12
private theorem box17479_15_gram8_checked : box17479_15_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_15_gram8_run box17479_15_gram8_left_eq box17479_15_gram8_right_eq box17479_15_gram9_checked box17479_15_gram12_checked

def box17479_15_gram6 : Tree 12 := .split 6 0x213032102130321021302150 0 5 (74830063046596) box17479_15_gram7 box17479_15_gram8
private theorem box17479_15_gram6_checked : box17479_15_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_15_gram6_run box17479_15_gram6_left_eq box17479_15_gram6_right_eq box17479_15_gram7_checked box17479_15_gram8_checked

def box17479_15_gram2 : Tree 12 := .split 1 0xa052 1 5 (77566578785745) box17479_15_gram3 box17479_15_gram6
private theorem box17479_15_gram2_checked : box17479_15_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_15_gram2_run box17479_15_gram2_left_eq box17479_15_gram2_right_eq box17479_15_gram3_checked box17479_15_gram6_checked

def box17479_15_gram1 : Tree 12 := .split 0 0x0 0 5 (115906242516301) box17479_15_gram2 box17479_15_gram19
private theorem box17479_15_gram1_checked : box17479_15_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_15_gram1_run box17479_15_gram1_left_eq box17479_15_gram1_right_eq box17479_15_gram2_checked box17479_15_gram19_checked

def box17479_15_gram0 : Tree 12 := .split 3 0xa87542533280 1 5 (121379273994599) box17479_15_gram1 box17479_15_gram30
private theorem box17479_15_gram0_checked : box17479_15_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_start = true :=
  Tree.checkToFrom_split_eq box17479_15_gram0_run box17479_15_gram0_left_eq box17479_15_gram0_right_eq box17479_15_gram1_checked box17479_15_gram30_checked

def box17479_15 : CoherenceTree 12 := .box box17479_15_gram0

theorem box17479_15_checked : box17479_15.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17479_15_gram0)
    box17479_15_start_eq box17479_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
